import VrfRefine.Rotatable.Statement.Joined
import VrfRefine.RotatableHash.Main
import Vrf.Transparency.Main.Bytes
namespace VrfRefine.Rotatable
theorem ForAll.onShake {P} (h : ForAll P) : OnShake P := fun cap long c =>
  h cap _ _ long c (RotatableHash.joins cap (le_trans (by norm_num) c))
theorem joined_of (a : ForAll Verifies) (b : ForAll Refuses) (c : ForAll Audits) (d : ForAll Evaluates) (e : ForAll Proves)
    (f : ForAll Rotates) (s : ForAll Stops) (t : ForAll Total) (v : ForAll Values) : Joined :=
  ⟨a.onShake, b.onShake, c.onShake, d.onShake, e.onShake, f.onShake, s.onShake, t.onShake, v.onShake,
    Vrf.Transparency.Bytes.builds, Vrf.Transparency.Bytes.separates⟩
end VrfRefine.Rotatable
