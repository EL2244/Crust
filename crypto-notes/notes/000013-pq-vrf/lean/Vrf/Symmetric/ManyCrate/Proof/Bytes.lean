import Vrf.Symmetric.ManyCrate.Statement.Bytes
import Vrf.Symmetric.ManyCrate.Proof.Joined
import Vrf.Symmetric.Written.Proof.Quantum
/-! # The bounds for many owners, on bytes -/
noncomputable section
namespace Vrf.Symmetric.Coded
open Classical Common Vrf.Core Vole Qrom Quantum AsconVrf
theorem manyQuantum : ManyQuantum := fun s In _ _ _ bytes m q d h n hb ν hν => by
  intro u root
  obtain ⟨a, b, c, -⟩ := carries s In bytes m q d h n hb
  refine ⟨a _ 3 (by decide) (Owners.honestly_still In u m), fun A v => ⟨(b A v).1, ?_⟩, fun A v => ?_⟩
  · exact ((b A v).2 _).trans_le
      (Owners.crateQuantum In u m ν _ q d h n (setting_crate s) (setting_wired s) hν (b A v).1.1 (b A v).1.2).2
  · have := Owners.crateTester In u m ν _ q d h n (setting_crate s) (setting_wired s) hν (c A v).1.1 (c A v).1.2
    exact ⟨this.1, (congrArg abs (c A v).2).trans_le this.2⟩
theorem manyJoined : ManyJoined := fun s In _ _ _ bytes m q d h n hb hm => by
  intro u W r hr hn hW z root
  obtain ⟨b, c⟩ := (carries s In bytes m q d h n hb).2.2.2 (both Ascon.P)
  refine ⟨fun A v => ?_, fun A v => ?_⟩
  · intro B γ δ
    have := Owners.crateJoined In u m B q d h n (setting_crate s) (setting_wired s) (b A v).1.1 (b A v).1.2 hm r hr hn hW
    have e : δ = _ := (b A v).2 (Owners.honestly In u m)
    exact ⟨(b A v).1, e.trans_le this.2.1, fun x y => e.trans_le (this.2.2 x y)⟩
  · intro B
    have := Owners.testerJoined In u m _ q d h n (setting_crate s) (setting_wired s) (c A v).1.1 (c A v).1.2 hm r hr hn hW
    exact ⟨fun t => ⟨⟨(c A v).1.1.1, fun k => caps_onward _ t ((c A v).1.1.2 k) _⟩,
      fun k => calls_onward _ t ((c A v).1.2 k) _⟩, (congrArg abs (c A v).2).trans_le this⟩
end Vrf.Symmetric.Coded
