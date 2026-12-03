import OMAStatements.S_arxiv_2608_17378
import SchubertGeom.TopPrimes
import SchubertGeom.CoverPatch

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_17378.main :=
  OMA.S_arxiv_2608_17378.Sweep.main_of_divisorStep
    OMA.S_arxiv_2608_17378.RichardsonComplete.sweepDensity_proved
    (fun n => OMA.S_arxiv_2608_17378.Sweep.divisorStep_of_topPrimes
      (OMA.S_arxiv_2608_17378.CoverPatch.incidencePatchContains_proved n)
      (OMA.S_arxiv_2608_17378.Sweep.topPrimeCover_proved n))

example : type_of% @_root_.OMA.S_arxiv_2608_17378.main := _root_.OMA.solution
#print axioms OMA.solution
