import NextBlock.Plants.OwnedBites
import Planted.ChainFacts
/-! The facts of OwnedBites, checked by the kernel. -/
set_option synthInstance.maxSize 2000
namespace ByteValidator.PlantedCases
open Kernel
attribute [local instance] Option.decidableExistsMem
theorem slh_nil (pk ctx m) : RefusalTests.slh pk ctx m [] = false := RefusalTests.slh_nil ..
theorem Clean.mono {l l' : List Str} (h : Clean l') (s : ∀ x ∈ l, x ∈ l') : Clean l := .map_on (fun x a y b => List.inj_on_of_nodup_map h
  (List.mem_eraseDups.2 (s x (List.mem_eraseDups.1 a))) (List.mem_eraseDups.2 (s y (List.mem_eraseDups.1 b)))) (nodup_dups _)
/-- With 64 bytes of evidence, inputs 0 and 1 show all strings. -/
def clr2 (l : Bool × Bool) : List Str := ((evs c0 (bO l)).getD []).flatMap (fun z => evc c0 z.1 z.2 0 ++ evc c0 z.1 z.2 1) ++
  [xO true, xO false].flatMap fun x => [sigc kO.nk kO.ak, tqc 5 kO.nk].flatMap fun y => [x, y, lsc kO.ak, tqc 2 (h32 x ++ h32 y)]
theorem clr_sub {l s} (h : ∀ z ∈ (evs c0 (bO l)).getD [], z.2.length ≤ 64) (m : s ∈ clr l) : s ∈ clr2 l := by
  refine List.mem_append.2 ((List.mem_append.1 m).imp_left fun m => ?_)
  obtain ⟨z, a, m⟩ := List.mem_flatMap.1 m; obtain ⟨j, -, m⟩ := List.mem_flatMap.1 m
  refine List.mem_flatMap.2 ⟨z, a, List.mem_append.2 ?_⟩
  rcases j with _ | j
  · exact .inl m
  · have := h z a
    simp only [evc, show z.2.length - 64 * (j + 1) = z.2.length - 64 * 1 by omega] at m ⊢
    exact .inr m
def FO2 (l : Bool × Bool) : Prop := ∃ ch ∈ parse c0 (bO l), Small c0 ch ∧ ch.purse = some 0 ∧ ch.pool c0 = 4 ∧ (∀ b ∈ bO l, (cols b).all (·.getD 11 [] = [])) ∧
  ((∀ z ∈ (evs c0 (bO l)).getD [], z.2.length ≤ 64) ∧ spread (clr2 l ++ near c0 ch nO) (kO.kx c0 ++ c0.pid) (wd (kO.cm c0) 0) = true) ∧
  ∃ u ∈ ch.moves, ∃ k ∈ (u.2.coins u.1).zip u.2.out, k.2 = cO l ∧ ∃ v ∈ ch.moves, k.1.1 ∈ v.2.ids
theorem FO2.fo {l} : FO2 l → FO l := fun ⟨ch, a, b, c, d, e, ⟨f, g⟩, u, u1, k, k1, k2, v, v1, v2⟩ => ⟨ch, a, b, c, d, e,
  (clean rfl g).mono fun _ m => List.mem_append.2 ((List.mem_append.1 m).imp_left (clr_sub f)), u, u1, k, k1, k2, v, v1, v2, by rw [slh_nil]; nofun⟩
fast clr2 nO kO bO cO Note.kx Move.coins cols
theorem fo : FO (true, true) ∧ FO (false, true) ∧ FO (true, false) :=
  (show FO2 _ ∧ FO2 _ ∧ FO2 _ by delta FO2; fast_decide).imp FO2.fo (.imp FO2.fo FO2.fo)
/-- Owned fails for a V with empty reports that takes one of the three chains. -/
theorem grab_loses {W : Warden} (l fl) (h : l ∈ [(true, true), (false, true), (true, false)]) (mu : Mute W.1) (v : ∀ r g, W.run c0 fl r g (bO l) ≠ none) : ¬ Owned W :=
  grabs l fl (by rcases h with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩; exacts [fo.1, fo.2.1, fo.2.2]) mu v
end ByteValidator.PlantedCases
#print axioms ByteValidator.PlantedCases.grab_loses
