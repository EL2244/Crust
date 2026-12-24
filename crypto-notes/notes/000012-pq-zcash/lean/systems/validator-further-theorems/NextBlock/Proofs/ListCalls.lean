import NextBlock.Proofs.FrontStepsFit
import NextBlock.Proofs.LaidRows
import NextBlock.Proofs.ListOrder
import Acceptance.AcceptanceProofs.DevicePress
/-! The explicit calls of a list; V's verifier beside the closer's front; strings of full trees. -/
set_option linter.deprecated false
namespace ByteValidator
open SealFront LaidStringsModel
theorem padX_eq : padX = padIn := bitsE.injective ((In_mid _ 3).symm.trans ((congrArg (kp.In 3 <| bits ·)
  ((by rw [Fast.mid_fast]; decide +kernel : mid padX 3 = .replicate 25 0).trans mid_pad.symm)).trans (In_mid _ 3)))
theorem inAt_ok {ι : Type} {W : ι → ℕ → ℕ → F} {lay : ι → List St} {gs : List (Grp ι)} (p : gs.Pairwise fun g h => g.c + g.len ≤ h.c ∨ h.c + h.len ≤ g.c)
    (h : ∀ g ∈ gs, g.G.Wf ∧ ∀ t ∈ g.its, Lays 0 g.G.P.ncall (lay t) fun a => Item0 W g.G t a 0) : let In := inAt (layAll lay gs)
    (∀ s, sites gs ≤ s → In s = padIn) ∧ ∀ g ∈ gs, ∀ i (l : i < g.its.size), Item0 W g.G g.its[i] In (g.c + i * g.s) := by
  induction p with
  | nil => exact ⟨fun _ _ => padX_eq, nofun⟩
  | @cons g gs p _ ih =>
    obtain ⟨x, y⟩ := ih fun g m => h g (.tail _ m)
    refine ⟨fun s l => ?_, List.forall_mem_cons.2 ⟨fun i l => ?_, fun u m i l => ?_⟩⟩
    · have := max_le_iff.1 l
      exact (if_neg (by dsimp only at this ⊢; omega)).trans (x s this.2)
    · obtain ⟨n, z⟩ := (h g (.head _)).2 _ (Array.getElem_mem l)
      have := g.site l
      have s : g.G.P.ncall ≤ g.s := by unfold Grp.s; split <;> omega
      have := z (fun m => inAt (layAll lay (g :: gs)) (g.c + i * g.s + m)) fun m v => (if_pos (by dsimp only; omega)).trans (by
        dsimp only
        rw [Nat.zero_add, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.mul_comm, SealLevels.div_of (by omega), SealLevels.mod_of (by omega), getElem!_pos (g.its.map _) i (by simpa using l)]
        simp [v])
      simpa only [Item0, Nat.zero_add] using this
    · have := u.site l
      have := p u m
      exact (y u m i l).congr (h u (.tail _ m)).1 fun m v => if_neg (by dsimp only; omega)
/-- The calls L of item i make its rows vanish, on the files of its step. -/
def LaidAs (f0 : Files Lib) (i : Item) (L : List St) : Prop := (i.st.step ≤ f0.x.two.toNat ∧ (f0.on i.st.step).Full) ∧
  ∃ b e, LaidWords (f0.on i.st.step) i b e ∧ L = layOf (f0.at i.st.step).tb i b e
attribute [local irreducible] SealFront.covers Files.W Prog.wf Tables.okW layOf in
theorem ver_lay {f0 : Files Lib} {l : List Item} {lay : Item → List St} (c : f0.coversBoth) (n : l.length ≤ 512) (h : ∀ i ∈ l, LaidAs f0 i (lay i)) :
    let gs := f0.groups l; let wd := f0.words f0.tb.pre f0.tb1.pre; let In := inAt (layAll lay gs)
    f0.ver l = SealLevels.back (sites gs) (front wd gs) ∧ sites gs ≤ 2 ^ 21 ∧ (∀ j, sites gs ≤ j → In j = padIn) ∧ FrontF (sites gs) (front wd gs) (frontP wd gs In) In := by
  intro gs
  have e : gs.map _ = _ := groups_sub _
  have m : ∀ g ∈ gs, g.its.size ≤ 8192 ∧ ∀ t ∈ g.its, t ∈ l ∧ g.G = if t.pair then (f0.on t.st.step).x.pair else (f0.on t.st.step).x.full := fun g m => by
    obtain ⟨s, -, y⟩ := List.mem_flatMap.1 (List.mem_filter.1 (e ▸ List.mem_map_of_mem m)).1
    rcases List.mem_pair.1 y with y | y <;> obtain ⟨y, z⟩ := Prod.ext_iff.1 y <;> dsimp only at y z <;> rw [y, z] <;>
    exact ⟨((List.length_filter_le _ _).trans (List.length_filter_le _ _)).trans (by omega), by simp +contextual⟩
  have sub : (gs.map (·.G)).Sublist [f0.x.pair, f0.x.full, f0.x.pair1, f0.x.full1] := by
    have := congrArg (List.map Prod.fst) e
    rw [List.map_map] at this
    exact (show gs.map (·.G) = _ from this) ▸ List.filter_sublist.map _
  have x := inAt_ok (W := fun t => (f0.on t.st.step).W t) (lay := lay) (gs := gs) (groups_apart _) fun g y => ⟨Prog.wf_of (by
    unfold Files.coversBoth covers at c
    simp only [Bool.and_eq_true, List.all_eq_true] at c
    exact (c.1 _ (sub.subset (List.mem_map_of_mem y))).1.1), fun t z => by
    obtain ⟨ok, b, d, k, r⟩ := h t ((m g y).2 t z).1
    have := lay_item ok.2 k
    rw [← ((m g y).2 t z).2] at this
    unfold Item0 at this ⊢
    exact r ▸ this⟩
  refine ⟨if_pos ?_, (sites_le fun i m => (h i m).1.2).trans (by omega), x.1, frontF (fun t => ?_) c le_rfl sub (fun g y => (m g y).1) _ x.2⟩
  · exact List.all_eq_true.2 (List.forall_mem_map.2 (List.forall_mem_map.2 fun i x => let ⟨ok, _, _, k, _⟩ := h i x; Bool.and_eq_true_iff.2 ⟨decide_eq_true ok.1, k.1.2⟩))
  · rw [Files.words, ← apply_ite Tables.pre]; exact (f0.on _).wlin t
/-! Full trees. -/
theorem up_full {lv : ℕ → Str} {u p} (h : lv p = H (frame 28 0 u)) : ∀ l, upTo u (fun l => tn 29 lv l (p / 2 ^ l ^^^ 1)) p l = tn 29 lv l (p / 2 ^ l)
  | 0 => by rw [pow_zero, Nat.div_one]; exact h.symm
  | l + 1 => by
    have := up_full h l
    rw [upTo] at this ⊢
    rw [climb, this, tn, pairOf, Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.div_div_eq_div_mul]
    generalize p / 2 ^ l = q
    rcases q.even_or_odd' with ⟨k, rfl | rfl⟩
    · rw [Nat.xor_one_of_even (even_two_mul k), show 2 * k / 2 = k by omega]; simp
    · rw [Nat.xor_one_of_odd (odd_two_mul_add_one k), show (2 * k + 1) / 2 = k by omega]; simp
theorem full_ok {D lv col} {pl : List ℕ} (d : 0 < D) (w : ∀ p < 64 * 2 ^ D, (lv p).length = 64) : (∀ t < 64, (Opn.full D lv col pl).top t = tn 29 lv D t ∧ (tn 29 lv D t).length = 64) ∧
    ∀ q, pl[q]! < 64 * 2 ^ D → lv pl[q]! = H (frame 28 0 (col q)) → LaidOpenings.At (.full D lv col pl) D q pl[q]! := by
  refine ⟨fun t l => ⟨tab_get _ l, by cases D; exacts [(nomatch d), H_len _]⟩, fun q l e => ⟨fun j _ => ?_, (tab_get _ (Nat.div_lt_of_lt_mul (by omega))).trans (up_full e D).symm⟩⟩
  cases j
  · rw [show 64 * 2 ^ D = 2 ^ (6 + D) from (pow_add 2 6 D).symm] at l w
    exact w _ (Nat.xor_lt_two_pow (by simpa using l) (Nat.one_lt_two_pow (by omega)))
  · exact H_len _
end ByteValidator
#print axioms ByteValidator.ver_lay
