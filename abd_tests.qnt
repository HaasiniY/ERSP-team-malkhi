// Directed tests: replay one interleaving against the literal Figure 2 and the fix.
// Run: quint test abd_tests.qnt --main=literalTest   (and --main=fixedTest)

module literalTest {
  import abd(N = 3, F = 1, QUORUM = 2, WRITEBACK = true, ADOPT_MAX = false,
             MAX_WRITES = 2, MAX_READS = 2).* from "./abd"
  // Figure 2 taken literally: reader 3 returns 1 although write(2) completed first
  run literalAllowsStaleReadTest =
    staleReadScenario.then(all { assert(not(NoStaleRead)), s' = s })
}

module fixedTest {
  import abd(N = 3, F = 1, QUORUM = 2, WRITEBACK = true, ADOPT_MAX = true,
             MAX_WRITES = 2, MAX_READS = 2).* from "./abd"
  // with val_i := max(val_i, max(info)), the same interleaving is safe
  run fixedPreventsStaleReadTest =
    staleReadScenario.then(all { assert(Safety), s' = s })
}

module noWritebackTest {
  import abd(N = 5, F = 2, QUORUM = 3, WRITEBACK = false, ADOPT_MAX = true,
             MAX_WRITES = 2, MAX_READS = 2).* from "./abd"
  // Without the R2 phase: reader 2 returns 1, then a later reader 3 returns 0
  run noWritebackAllowsInversionTest =
    inversionScenario.then(all {
      assert(s.history.exists(r => r.reader == 3 and r.v == 0)),
      assert(not(NoNewOldInversion)),
      assert(NoStaleRead),            // property 1 still holds; only property 2 breaks
      s' = s })
}
