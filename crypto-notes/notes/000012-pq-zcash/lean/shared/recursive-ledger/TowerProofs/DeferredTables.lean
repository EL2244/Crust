import TowerProofs.SlotPrograms
/-! The deferred tables, defined from the relations: programs (TP), the node's gate forms (NU, NW, NC). -/
namespace TowerProofs.SlotProgramsModel
open TowerProofs.Rows
def sm (n : Nat) (f : Nat → Q) : Q := n.fold (fun i _ s => s + f i) 0
def ppos (p b : Nat) : Nat := if p < 20 then (io (b % 4) + p / 2) * 64 + p % 2 * 32 + b / 4 % 8 * 4 + b / 32 else (p - 20) * 128 + b
/-- weight of view v of place p under the inner factors -/
def inner (VT : Array (Array Q)) (x : Nat → Nat → Q) (p v : Nat) : Q := if 52 ≤ p then x 4 ((p - 52) / 64) * x 3 ((p - 52) % 64) else
  sm 128 fun b => (VT.getD v #[]).getD b 0 * (x 4 (ppos p b / 64) * x 3 (ppos p b % 64))
/-- inn = inner VT x, tabulated by the caller -/
def tabP (P : Prog) (x : Nat → Nat → Q) (inn : Nat → Nat → Q) : Q :=
  let f := P.form.map fun l => l.foldl (fun s t => s + t.2.2 * (x 7 (t.1 / 4096 / 64) * x 6 (t.1 / 4096 % 64) * inn (t.1 % 4096) t.2.1)) 0
  sm 4 fun k => let s := [P.sa, P.sb, P.sc, P.sx].getD k #[]; x 5 k * sm ((s.size + 63) / 64) fun h => x 2 (h / 64) * x 1 (h % 64) * sm 64 fun i => x 0 i * f.getD (s.getD (64 * h + i) 0) 0
section
variable {M : Type} [Add M] [Zero M] (w : Nat → Pl M) (l : Nat) (u : Nat → Pl M) (H : Nat → Half M) (s : St M)
def hA (g : Nat) : Pl M := fun k c => if g < 112 ∧ g % 8 < 6 ∧ ¬ (l = 3 ∧ k = 7) then (H (g / 8)).p (g % 8) k c + u g k c else 0
def hB (g : Nat) : Pl M := fun k c => if g < 112 ∧ g % 8 < 6 then (H (g / 8)).r (g % 8) k c + u g k c else 0
def hC (g : Nat) : Pl M := fun k c =>
  if g < 112 then
    if g % 8 < 6 then (if l = 3 then (if k = 7 then 0 else u g k c + w (xl (6 * (g / 8) + g % 8)) (k + 1) c) else u g k c)
    else if g % 8 = 6 then (if l = 3 then rot (H (g / 8)).x 1 (sb (g / 8)) k c + b0 w (g / 8) k c else rot (H (g / 8)).x 2 (sb (g / 8)) k c)
    else 0
  else if g < 116 then [s.a, s.b, s.c, s.d].getD (g - 112) p0 k c + w (io l + 6 + (g - 112)) k c
  else 0
theorem hABC (cc cd) : gA w l cc cd u = hA l u (hf w l cc cd u) ∧ gB w l cc cd u = hB u (hf w l cc cd u) ∧ gC w l cc cd u = hC w l u (hf w l cc cd u) (st w l cc cd u 14) := ⟨rfl, rfl, rfl⟩
end
/-- tables 0..3 committed lanes, 4..6 wires (with al^3 on the output rows below), 7..10 constants -/
def tabN (t : Nat) (x : Nat → Nat → Q) : Q := x 1 0 * x 6 0 * x 7 0 * sm 2 fun n =>
  let a := (Array.range 128).map fun g => (Array.range 32).map fun z => x 4 g * x 3 (32 * n + z); let v : Nat → Pl Q := fun g => look (a.getD g #[])
  let l := if t < 4 then t else if t < 7 then t - 3 else t - 7
  let w := if t < 4 then v else fun _ => p0; let u := if t = 0 then wire0 w else if 4 ≤ t ∧ t < 7 then v else fun _ => p0
  let c := fun i => look ((Array.range 32).map fun z => if t < 7 then 0 else x 4 (64 * i + 32 * n + z) * x 3 0); let cc := c 0; let cd := c 1
  let H := (Array.range 14).map (hf w l cc cd u); let s := st w l cc cd u 14; let H := fun h => H.getD h ⟨w, w, p0, s⟩
  sm 128 fun g => x 2 g * sm 32 fun z => let k := Fin.ofNat 8 (z / 4); let j := Fin.ofNat 4 z
    x 0 (32 * n + z) * (x 5 0 * hC w l u H s g k j + x 5 1 * hA l u H g k j + x 5 2 * hB u H g k j + if g / 4 = 28 ∧ 4 ≤ t then x 5 3 * u g k j else 0)
end TowerProofs.SlotProgramsModel
