import Planted.EmptyReportWardens
import Planted.KernelAes
/-! The facts on the explicit chains, checked by the kernel, and the failures that rest on them. -/
set_option Elab.async false
namespace ByteValidator.PlantedCases
open Kernel
attribute [local instance] Option.decidableExistsMem
/-- The strings of a note, less those under its names; the list of a chain with these in the place of the note's. -/
def under (c : Cfg) (o : Note) : List Str := [o.nkc c, o.pkc c, o.owc c, o.call c]
def near (c : Cfg) (ch : Chain) (N : Claims) : List Str := npubs c ch {N with notes := []} ++ N.notes.flatMap (under c)
theorem pubs_one {c ch o s} (m : s ∈ pubs c ch [o]) : s ∈ pubs c ch [] ++ under c o ∨
    ∃ f < 1024, s = two 10 f (o.kx c ++ c.pid) (wd (o.cm c) 0) ∨ s = two 12 0 (H (two 10 f (o.kx c ++ c.pid) (wd (o.cm c) 0))) [] := by
  simp only [under, pubs, List.mem_append, List.flatMap_singleton, List.flatMap_nil, List.append_nil] at m ⊢
  rcases m with m | m | m | m | m | m | m
  iterate 6 simp only [m, true_or, or_true]
  obtain ⟨f, l, m⟩ := List.mem_flatMap.1 m
  exact .inr ⟨f, List.mem_range.1 l, by simpa using m⟩
theorem clean {c ch o l} {N : Claims} (e : N.notes = [o]) (h : spread (l ++ near c ch N) (o.kx c ++ c.pid) (wd (o.cm c) 0) = true) :
    Clean (l ++ npubs c ch N) := spread_ok h fun s m => by
  simp only [near, npubs, e, List.flatMap_singleton] at m ⊢
  rw [List.mem_append, List.mem_append] at m
  rcases m with m | m | m
  · exact .inl (List.mem_append_left _ m)
  · refine (pubs_one m).imp_left fun m => ?_
    simp only [List.mem_append] at m ⊢
    rcases m with m | m <;> simp only [m, true_or, or_true]
  · exact .inl (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ m)))
/-- Fact, with b in the place of Clean. -/
def Batch (o : List Str × Claims) (b : Chain → Bool) (E : Chain → Prop) : Prop := ∃ ch ∈ parse c0 o.1, Small c0 ch ∧ ch.purse = some 0 ∧ 0 ≤ ch.pool c0 ∧
  ch.pool c0 ≤ 10 ∧ (ch.mints.map (·.cm c0) ++ ch.forms.flatMap (·.cms)).Nodup ∧ (∀ n ∈ o.2.notes, n.Fits) ∧ b ch = true ∧ E ch
theorem Batch.fact {o b E} (c : ∀ ch, b ch = true → Clean (npubs c0 ch o.2)) : Batch o b E → Fact o E :=
  fun ⟨ch, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ⟨ch, h1, h2, h3, h4, h5, h6, h7, c ch h8, h9⟩
fast spread parted near parse Chain.purse Chain.born Chain.file Mint.cm Note.nf Acct.akc Plan.B oA oB oC oD
theorem factA : Fact oA EA := Batch.fact (fun _ => clean (l := []) rfl) (by delta Batch EA; fast_decide)
theorem factB : Fact oB EB := Batch.fact (fun _ => clean (l := []) rfl) (by delta Batch EB; fast_decide)
theorem factD : Fact oD ED := Batch.fact (fun _ => parted_ok) (by delta Batch ED; fast_decide)
theorem factC : Fact (oC .pad) (EC .pad) := Batch.fact (fun _ => clean (l := []) rfl) (by delta Batch EC; fast_decide)
/-- The fact of theft_bite at one key. -/
theorem factKey : Fact (oC (.key (vk (le 32 7)) (zero 64))) (EC (.key (vk (le 32 7)) (zero 64))) :=
  Batch.fact (fun _ => clean (l := []) rfl) (by delta Batch EC; fast_decide)
variable {W : Warden} (S : Rig W)
/-- A warden with empty reports fails if it takes one of the four chains. -/
theorem mute_loses (a : S.Acc oA.1 ∨ S.Acc oB.1 ∨ S.Acc oD.1 ∨ S.Acc (oC .pad).1) : ¬ Bounds W :=
  a.elim (inflate S factA) (·.elim (twice S factB) (·.elim (overcap S factD) (pad_fails S factC)))
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.factKey
#print axioms ByteValidator.PlantedCases.mute_loses
