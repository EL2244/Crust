import Proofs.SeenBootsKeyed
import Proofs.Takes
import Proofs.LoadStream
import Proofs.Paid
import Proofs.Lands
/-! The device's theorem. -/
theorem PrimeDesign.screens : PrimeDesign.Screens := ⟨PrimeDesign.ScanRecords.found_of PrimeDesign.histFile_ok, PrimeDesign.ScanRecords.finds, PrimeDesign.ScreenSeen.seen, PrimeDesign.ScreenTakes.loads, PrimeDesign.ScreenTakes.stream, PrimeDesign.ScreenTakes.takes, PrimeDesign.ScreenSeen.boots, PrimeDesign.ScreenSeen.keyed, 
  PrimeDesign.LandingProof.made, PrimeDesign.LandingProof.landsAll, PrimeDesign.shopRun⟩
#print axioms PrimeDesign.screens
