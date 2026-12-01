// -*- mode: Bluespec; -*-
/**
 * Unbounded ABD emulator of an atomic single-writer multi-reader register
 * Attiya, Bar-Noy, Dolev, "Sharing Memory Robustly in Message-Passing Systems"
 * Section 4, Figure 2 (complete network, up to F crash failures).
 *
 * Modeling choices
 *  - Processors are 1..N. Processor 1 is the writer; the rest are readers.
 *    Every processor also runs `ack` (it stores a copy of the register).
 *  - The network is a set of in-flight messages. Delivery is nondeterministic,
 *    so messages can be delayed arbitrarily and reordered (asynchrony).
 *  - `communicate` is modeled as: broadcast to everyone (including yourself),
 *    then count replies until QUORUM have arrived. Each message carries an
 *    operation number `op`; a reply whose `op` is not the current one is a
 *    late ack from an older operation and is ignored. This plays the role of
 *    the `status(j) = notsent` branch / ping-pong in Figure 1.
 *  - Values are identified with their integer labels, as in the paper.
 *  - Crashes: up to F processors may stop at any time, even mid-operation.
 *    Messages to a crashed processor are never delivered; messages it sent
 *    before crashing may still arrive.
 *  - Ghost variables (lastWrite, lastRead, history) exist only to state
 *    the specification; the algorithm never reads them.
 */
module abd {
  // ---------------- parameters ----------------
  const N: int            // number of processors
  const F: int            // max crash failures (paper: floor((N-1)/2))
  const QUORUM: int       // replies waited for (paper: ceil((N+1)/2))
  const WRITEBACK: bool   // does a read run its second phase (R2)?
  const MAX_WRITES: int   // bound on writes, keeps the state space finite
  const MAX_READS: int    // bound on reads per reader
  const ADOPT_MAX: bool   // false: val_i := max(info)          (Figure 2, literally)
                          // true:  val_i := max(val_i, max(info)) (never lower a replica)

  pure val PROCS = 1.to(N)
  pure val WRITER = 1
  pure val READERS = 2.to(N)
  pure val MAJ = N / 2 + 1     // a true majority, used by the helper invariants

  pure def max(a: int, b: int): int = if (a > b) a else b

  // ---------------- types ----------------
  // kinds: "W", "ACKW"   (write)
  //        "R1", "VAL"   (read, query phase)
  //        "R2", "ACKR2" (read, write-back phase)
  type Msg = { kind: str, src: int, dst: int, v: int, op: int }

  // local state of a reader's current read operation
  type ReadState = {
    phase: str,        // "idle" | "query" | "writeback"
    op: int,           // number of this reader's current read
    acks: Set[int],    // who has replied in the current phase
    maxv: int,         // max value seen in the query phase
    floorW: int,       // ghost: lastWrite when this read started
    floorR: int        // ghost: lastRead when this read started
  }

  // ghost record of a finished read, used to state the specification
  type ReadRec = { reader: int, op: int, v: int, floorW: int, floorR: int, ceil: int }

  type State = {
    value: int -> int,     // val_j: newest value processor j knows
    msgs: Set[Msg],        // messages in flight
    crashed: Set[int],
    wLabel: int,           // label of the writer's latest (started) write
    wActive: bool,         // is a write in progress?
    wAcks: Set[int],       // ACK-W replies for the current write
    rs: int -> ReadState,
    // ghost / history variables
    lastWrite: int,        // label of the last COMPLETED write
    lastRead: int,         // largest value returned by any COMPLETED read
    history: Set[ReadRec], // every completed read
    valDropped: bool       // did any val_j ever decrease?
  }

  var s: State

  // ---------------- helpers ----------------
  pure def bcast(kind: str, src: int, v: int, op: int): Set[Msg] =
    PROCS.map(d => { kind: kind, src: src, dst: d, v: v, op: op })

  pure def reply(m: Msg, kind: str, v: int): Msg =
    { kind: kind, src: m.dst, dst: m.src, v: v, op: m.op }

  pure def setVal(st: State, p: int, x: int): State =
    { ...st,
      value: st.value.set(p, x),
      valDropped: st.valDropped or x < st.value.get(p) }

  pure val idleRead: ReadState =
    { phase: "idle", op: 0, acks: Set(), maxv: 0, floorW: 0, floorR: 0 }

  // a read returns: record it in the history (ghost) and go idle
  pure def finishRead(st: State, i: int): State = {
    val r = st.rs.get(i)
    val rec = { reader: i, op: r.op, v: r.maxv,
                floorW: r.floorW, floorR: r.floorR, ceil: st.wLabel }
    { ...st,
      rs: st.rs.set(i, { ...r, phase: "idle", acks: Set() }),
      history: st.history.union(Set(rec)),
      lastRead: max(st.lastRead, r.maxv) }
  }

  // ---------------- message handling (procedure ack + reply processing) ----------------
  pure def deliver(st0: State, m: Msg): State = {
    val st = { ...st0, msgs: st0.msgs.exclude(Set(m)) }
    val j = m.dst
    if (m.kind == "W") {
      // ack_j on <W, val_w>: val_j := max(val_w, val_j); reply ACK-W
      val st2 = setVal(st, j, max(m.v, st.value.get(j)))
      { ...st2, msgs: st2.msgs.union(Set(reply(m, "ACKW", 0))) }
    } else if (m.kind == "R1") {
      // ack_j on <R1>: reply with val_j
      { ...st, msgs: st.msgs.union(Set(reply(m, "VAL", st.value.get(j)))) }
    } else if (m.kind == "R2") {
      // ack_j on <R2, val_i>: val_j := max(val_i, val_j); reply ACK-R2
      val st2 = setVal(st, j, max(m.v, st.value.get(j)))
      { ...st2, msgs: st2.msgs.union(Set(reply(m, "ACKR2", 0))) }
    } else if (m.kind == "ACKW") {
      // writer collects acks for the current write only
      if (st.wActive and m.op == st.wLabel) {
        val acks = st.wAcks.union(Set(m.src))
        if (acks.size() >= QUORUM)
          { ...st, wAcks: acks, wActive: false, lastWrite: st.wLabel }  // write completes
        else
          { ...st, wAcks: acks }
      } else st  // late ack of an older write
    } else if (m.kind == "VAL") {
      val r = st.rs.get(j)
      if (r.phase == "query" and m.op == r.op) {
        val r2 = { ...r, acks: r.acks.union(Set(m.src)), maxv: max(r.maxv, m.v) }
        if (r2.acks.size() >= QUORUM) {
          // Figure 2: val_i := max{info(j)}. Reader i is also a replica, so a
          // literal assignment can LOWER a value i stored from a newer write.
          val adopted = if (ADOPT_MAX) max(st.value.get(j), r2.maxv) else r2.maxv
          val st2 = setVal({ ...st, rs: st.rs.set(j, r2) }, j, adopted)
          if (WRITEBACK)
            // second phase: communicate(<R2, val_i>)
            { ...st2,
              rs: st2.rs.set(j, { ...r2, phase: "writeback", acks: Set() }),
              msgs: st2.msgs.union(bcast("R2", j, r2.maxv, r2.op)) }
          else
            finishRead(st2, j)   // mutation: return right after the query
        } else { ...st, rs: st.rs.set(j, r2) }
      } else st  // late reply from an older read
    } else if (m.kind == "ACKR2") {
      val r = st.rs.get(j)
      if (r.phase == "writeback" and m.op == r.op) {
        val r2 = { ...r, acks: r.acks.union(Set(m.src)) }
        if (r2.acks.size() >= QUORUM)
          finishRead({ ...st, rs: st.rs.set(j, r2) }, j)   // read returns maxv
        else { ...st, rs: st.rs.set(j, r2) }
      } else st
    } else st
  }

  // ---------------- actions ----------------
  action init = all {
    s' = {
      value: PROCS.mapBy(_ => 0),
      msgs: Set(),
      crashed: Set(),
      wLabel: 0, wActive: false, wAcks: Set(),
      rs: PROCS.mapBy(_ => idleRead),
      lastWrite: 0, lastRead: 0, history: Set(), valDropped: false
    }
  }

  // write_w: val_w := val_w + 1; communicate(<W, val_w>)
  action startWrite = all {
    not(s.crashed.contains(WRITER)),
    not(s.wActive),
    s.wLabel < MAX_WRITES,
    val l = s.wLabel + 1
    val st = setVal(s, WRITER, l)
    s' = { ...st, wLabel: l, wActive: true, wAcks: Set(),
           msgs: st.msgs.union(bcast("W", WRITER, l, l)) }
  }

  // read_i, phase 1: communicate(<R1>)
  action startRead(i: int): bool = {
    val r = s.rs.get(i)
    all {
      not(s.crashed.contains(i)),
      r.phase == "idle",
      r.op < MAX_READS,
      val op = r.op + 1
      s' = { ...s,
             rs: s.rs.set(i, { phase: "query", op: op, acks: Set(), maxv: 0,
                               floorW: s.lastWrite, floorR: s.lastRead }),
             msgs: s.msgs.union(bcast("R1", i, 0, op)) }
    }
  }

  // the network delivers some in-flight message to a live processor
  action deliverMsg(m: Msg): bool = all {
    s.msgs.contains(m),
    not(s.crashed.contains(m.dst)),
    s' = deliver(s, m)
  }

  // a processor crashes (stops forever)
  action crash(p: int): bool = all {
    s.crashed.size() < F,
    not(s.crashed.contains(p)),
    s' = { ...s, crashed: s.crashed.union(Set(p)) }
  }

  action stutter = s' = s

  action step = any {
    startWrite,
    { nondet i = READERS.oneOf()
      startRead(i) },
    all { s.msgs.size() > 0,
          nondet m = s.msgs.oneOf()
          deliverMsg(m) },
    { nondet p = PROCS.oneOf()
      crash(p) },
    stutter,
  }

  // ================= SPECIFICATIONS =================

  // (1) Atomicity, property 1: a read returns the last write completed before
  //     it started, or a concurrent write. Never older, never a value that was
  //     not written yet.
  val NoStaleRead = s.history.forall(r => r.v >= r.floorW and r.v <= r.ceil)

  // (2) Atomicity, property 2: if read R1 finished before read R2 started,
  //     R2 returns a value at least as new as R1's.
  val NoNewOldInversion = s.history.forall(r => r.v >= r.floorR)

  // Helper (inductive) invariants: the quorum facts behind Lemma 4.4.
  val MajorityHoldsLastWrite =
    PROCS.filter(p => s.value.get(p) >= s.lastWrite).size() >= MAJ
  val MajorityHoldsLastRead =
    PROCS.filter(p => s.value.get(p) >= s.lastRead).size() >= MAJ

  // Sanity: labels the network carries were really produced by the writer.
  val NoFabricatedValues =
    PROCS.forall(p => s.value.get(p) <= s.wLabel) and
    s.msgs.forall(m => m.v <= s.wLabel)

  // Exploratory (NOT required by the paper): per-processor monotonicity.
  val ValNeverDecreases = not(s.valDropped)

  val Safety = NoStaleRead and NoNewOldInversion and
               MajorityHoldsLastWrite and MajorityHoldsLastRead and
               NoFabricatedValues

  // Witnesses: these SHOULD be violated. A violation is a trace proving the
  // model actually reaches interesting states (the safety checks aren't vacuous).
  val WitnessReadCompletes = s.history.size() == 0
  val WitnessReadSeesSecondWrite = s.history.forall(r => r.v < 2)
  val WitnessConcurrentReadSeesNewValue =
    s.history.forall(r => r.v <= r.floorW)

  // ---------------- directed scenario (used by abd_tests.qnt) ----------------
  pure def M(k: str, a: int, b: int, v: int, op: int): Msg =
    { kind: k, src: a, dst: b, v: v, op: op }

  // Processor 1 = writer, 2 and 3 = readers.
  run staleReadScenario =
    init
    // 1. write(1) reaches everyone, acked by 1 and 2 -> completes
    .then(startWrite)
    .then(deliverMsg(M("W", 1, 1, 1, 1))).then(deliverMsg(M("W", 1, 2, 1, 1)))
    .then(deliverMsg(M("W", 1, 3, 1, 1)))
    .then(deliverMsg(M("ACKW", 1, 1, 0, 1))).then(deliverMsg(M("ACKW", 2, 1, 0, 1)))
    // 2. reader 2 starts a read; processors 2 and 3 reply "1" (replies in flight)
    .then(startRead(2))
    .then(deliverMsg(M("R1", 2, 2, 0, 1))).then(deliverMsg(M("R1", 2, 3, 0, 1)))
    // 3. write(2) reaches 1 and 2 only, and completes (3's copy is delayed)
    .then(startWrite)
    .then(deliverMsg(M("W", 1, 1, 2, 2))).then(deliverMsg(M("W", 1, 2, 2, 2)))
    .then(deliverMsg(M("ACKW", 1, 1, 0, 2))).then(deliverMsg(M("ACKW", 2, 1, 0, 2)))
    // 4. reader 2's old replies arrive: val_2 := max{1,1} = 1 (literal) overwrites 2
    .then(deliverMsg(M("VAL", 2, 2, 1, 1))).then(deliverMsg(M("VAL", 3, 2, 1, 1)))
    // 5. reader 3 starts a read AFTER write(2) completed; queries 2 and 3
    .then(startRead(3))
    .then(deliverMsg(M("R1", 3, 2, 0, 1))).then(deliverMsg(M("R1", 3, 3, 0, 1)))
    .then(all { s.rs.get(3).floorW == 2, s' = s })
    .then(deliverMsg(M("VAL", 2, 3, s.value.get(2), 1)))
    .then(deliverMsg(M("VAL", 3, 3, 1, 1)))
    // 6. write-back phase of reader 3
    .then(deliverMsg(M("R2", 3, 2, s.rs.get(3).maxv, 1)))
    .then(deliverMsg(M("R2", 3, 3, s.rs.get(3).maxv, 1)))
    .then(deliverMsg(M("ACKR2", 2, 3, 0, 1))).then(deliverMsg(M("ACKR2", 3, 3, 0, 1)))
    .then(all { s.history.exists(r => r.reader == 3), s' = s })

  // Needs N = 5. Shows why the write-back phase exists (new-old inversion).
  run inversionScenario =
    init
    // write(1) has reached ONLY the writer itself so far
    .then(startWrite)
    .then(deliverMsg(M("W", 1, 1, 1, 1)))
    // reader 2 queries {1, 4, 5}: sees 1 from the writer
    .then(startRead(2))
    .then(deliverMsg(M("R1", 2, 1, 0, 1))).then(deliverMsg(M("R1", 2, 4, 0, 1)))
    .then(deliverMsg(M("R1", 2, 5, 0, 1)))
    .then(deliverMsg(M("VAL", 1, 2, 1, 1))).then(deliverMsg(M("VAL", 4, 2, 0, 1)))
    .then(deliverMsg(M("VAL", 5, 2, 0, 1)))
    // (with write-back, reader 2 would now push 1 to a majority; without it, it returns 1)
    .then(all { s.history.exists(r => r.reader == 2 and r.v == 1), s' = s })
    // reader 3 starts AFTER reader 2 finished, queries {3, 4, 5}: all still 0
    .then(startRead(3))
    .then(deliverMsg(M("R1", 3, 3, 0, 1))).then(deliverMsg(M("R1", 3, 4, 0, 1)))
    .then(deliverMsg(M("R1", 3, 5, 0, 1)))
    .then(deliverMsg(M("VAL", 3, 3, 0, 1))).then(deliverMsg(M("VAL", 4, 3, 0, 1)))
    .then(deliverMsg(M("VAL", 5, 3, 0, 1)))
}

// ---------------- configurations ----------------

// Figure 2 taken literally: N = 3, tolerates 1 crash
module abd3_literal {
  import abd(N = 3, F = 1, QUORUM = 2, WRITEBACK = true, ADOPT_MAX = false,
             MAX_WRITES = 2, MAX_READS = 2).*
}

// Fixed reader update (never lower a stored value): N = 3
module abd3 {
  import abd(N = 3, F = 1, QUORUM = 2, WRITEBACK = true, ADOPT_MAX = true,
             MAX_WRITES = 2, MAX_READS = 2).*
}

// Fixed reader update: N = 5, tolerates 2 crashes
module abd5 {
  import abd(N = 5, F = 2, QUORUM = 3, WRITEBACK = true, ADOPT_MAX = true,
             MAX_WRITES = 2, MAX_READS = 2).*
}

// Mutation A: drop the write-back phase -> new-old inversion expected
module abd5_noWriteback {
  import abd(N = 5, F = 2, QUORUM = 3, WRITEBACK = false, ADOPT_MAX = true,
             MAX_WRITES = 2, MAX_READS = 2).*
}

// Mutation B: wait for fewer than a majority -> stale reads expected
module abd3_smallQuorum {
  import abd(N = 3, F = 1, QUORUM = 1, WRITEBACK = true, ADOPT_MAX = true,
             MAX_WRITES = 2, MAX_READS = 2).*
}
