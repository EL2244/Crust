import Vrf.Transparency.Proof.Tight
import Vrf.Transparency.Proof.Many
/-! # The bound by loads: figures, many keys and planted labels -/
set_option exponentiation.threshold 2000
noncomputable section
namespace Vrf.Transparency.Ideal
open Classical Common Vrf.Core Vrf.Early Fintype
open scoped ENNReal

section
variable {B K : Type} [AddCommGroup B] [AddCommGroup K] [Fintype B] [Fintype K] {inn out : K →+ B} {q N D : ℕ}
omit [AddCommGroup K] [Fintype K] in
theorem crowd_le (H : AddSubgroup B) (L : ℕ) {M : ℕ} (h : N ≤ M) :
    crowd H N L ≤ M ^ (L + 1) / (L + 1).factorial * (Nat.card H / card B) ^ L := by
  rw [crowd]; gcongr
  exact (Nat.choose_le_pow_div (α := ℝ) ..).trans (by gcongr)
theorem last_le {M M' : ℕ} (hq : q ≤ 2 ^ 128) (h : N ≤ M) (h' : D ≤ M') :
    2 * N * (N + (D + 1) * q) / (2 ^ 320 - q : ℝ) ≤ N ^ 2 / 2 ^ 318 + q * (2 * M * (M' + 1) / (2 ^ 320 - 2 ^ 128)) := by
  have h₁ : (2 ^ 320 - 2 ^ 128 : ℝ) ≤ 2 ^ 320 - q := sub_le_sub_left (by exact_mod_cast hq) _
  have h₂ : (2 * 2 ^ 318 : ℝ) ≤ 2 ^ 320 - 2 ^ 128 := by norm_num
  have h₃ : (0 : ℝ) < 2 ^ 318 := by positivity
  generalize (2 ^ 320 - 2 ^ 128 : ℝ) = x at *; generalize (2 ^ 320 - q : ℝ) = y at *; generalize (2 ^ 318 : ℝ) = z at *
  have : 0 < x := by linarith
  calc _ ≤ 2 * N * (N + (D + 1) * q) / x := by gcongr
    _ = 2 * N ^ 2 / x + q * (2 * N * (D + 1) / x) := by ring
    _ ≤ 2 * N ^ 2 / (2 * z) + q * (2 * M * (M' + 1) / x) := by gcongr
    _ = _ := by rw [mul_div_mul_left _ _ two_ne_zero]
theorem below {ε : ℝ} (h : ∀ L L', 1 ≤ L → 1 ≤ L' → q < card B → ε ≤ loadBound inn out q N D L L') : Below inn out q N D ε := by
  refine ⟨h, fun s hq => ?_⟩
  have hi : ∀ κ, Sized κ inn out → Nat.card inn.range = 2 ^ κ := fun κ s => by
    rw [← s.key, ← Nat.card_eq_fintype_card]; exact (Nat.card_congr (AddMonoidHom.ofInjective s.inj).toEquiv).symm
  have q0 : (0 : ℝ) ≤ q := q.cast_nonneg
  have key {κ} (s : Sized κ inn out) (L L' M M' : ℕ) (hL : 1 ≤ L) (hL' : 1 ≤ L') (hN : N ≤ M) (hD : D ≤ M') (c : ℝ)
      (hc : max (L / 2 ^ κ : ℝ) (L' / 2 ^ 128) + (M ^ (L + 1) / (L + 1).factorial * (2 ^ κ / 2 ^ 320) ^ L / 2 ^ κ +
        M ^ (L' + 1) / (L' + 1).factorial * (2 ^ 128 / 2 ^ 320) ^ L' / 2 ^ 128) + 2 * M * (M' + 1) / (2 ^ 320 - 2 ^ 128) ≤ c / 2 ^ 128) :
      ε ≤ c * q / 2 ^ 128 + N ^ 2 / 2 ^ 318 := by
    refine (h L L' hL hL' (by rw [s.block]; omega)).trans ?_
    have a := crowd_le inn.range L hN; have a' := crowd_le out.range L' hN
    have b := last_le hq hN hD
    have := mul_le_mul_of_nonneg_left hc q0
    rw [loadBound]
    generalize crowd inn.range N L = x at *; generalize crowd out.range N L' = y at *
    rw [hi _ s, s.block] at a; rw [s.image, s.block] at a'; rw [hi _ s, s.image, s.block]
    push_cast at *
    have := mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right a (c := 2 ^ κ) (by positivity))
      (div_le_div_of_nonneg_right a' (c := 2 ^ 128) (by positivity))) q0
    rw [mul_comm c, mul_div_assoc (q : ℝ)]; linarith
  rcases s with s | s
  · exact ⟨fun a b => key s 1 1 _ _ le_rfl le_rfl a b _ (by norm_num [Nat.factorial]),
      fun a b => key s 2 2 _ _ one_le_two one_le_two a b _ (by norm_num [Nat.factorial]),
      fun a b => key s 2 2 _ _ one_le_two one_le_two a b _ (by norm_num [Nat.factorial])⟩
  · exact ⟨fun a b => key s 1 1 _ _ le_rfl le_rfl a b _ (by norm_num [Nat.factorial]),
      fun a b => key s 3 2 _ _ (by omega) one_le_two a b _ (by norm_num [Nat.factorial]),
      fun a b => key s 3 2 _ _ (by omega) one_le_two a b _ (by norm_num [Nat.factorial])⟩
theorem Below.mono {ε ε' : ℝ} (h : Below inn out q N D ε) (e : ε' ≤ ε) : Below inn out q N D ε' :=
  below fun L L' a b c => e.trans (h.1 L L' a b c)
end

theorem free_congr {B X Y : Type} [AddCommGroup B] [Fintype B] {H : AddSubgroup B} {p : PMF X} {l : PMF Y} {q : Y → PMF X}
    (e : ∀ ψ, mean p ψ = mean l fun y => mean (q y) ψ) {fs : List (X → B)} (h : ∀ y, Free H (q y) fs) : Free H p fs :=
  fun x y n j => (e _).trans_le (mean_le _ fun a _ => h a x y n j)
theorem free_map {B X Y : Type} [AddCommGroup B] [Fintype B] {H : AddSubgroup B} {p : PMF Y} (g : Y → X) {fs : List (X → B)}
    (h : Free H p (fs.map (· ∘ g))) : Free H (p.map g) fs := fun x y n j => by
  simpa [Function.comp_def] using h x y n j

theorem tightMany : TightMany := by
  intro B K Q A r _ _ _ _ inn out E D q n cq cn
  have : Nonempty B := ⟨0⟩
  let b : Batch B Unit (Fin r → B) (fun _ => Fin r) fun _ => Fin r → B × B :=
    ⟨fun _ => unif _, fun _ _ => true, fun _ i a => a i, fun _ a v i => (a i, v i),
      fun _ i x H => mean_coord H i (fun _ => x) fun _ _ => rfl,
      fun _ i j H ne => mean_coord H i (· j) fun _ _ => Function.update_of_ne ne.symm ..⟩
  replace cn : Law.Calls (fun x : _ ⊕ Q ⊕ Unit => x matches .inr (.inr _)) D n := cn
  refine below fun L L' hL hL' hq => le_of_eq_of_le ?_ (b.load_bound inn out E D (fun _ => by simp) cq
    (by convert cn using 1; funext x; rcases x with _ | _ | _ <;> rfl) (fun s _ π hπ H L hL P => ?_) L L' hL hL' hq)
  · have : b.idealLaw () = unif (Fin r → B × B) := ext_mean fun ψ => by
      rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow ..).symm, mean_unif_prod]; simp [b, Batch.idealLaw]; rfl
    simp only [manyWeak, Batch.adv, ← this]; congr! 5 <;> exact congrArg (Prog.via · _) (funext fun c => by cases c <;> rfl)
  refine (b.excess_le _ hπ H (d := 0) (m := r) hL (fun _ => []) (fun _ => Finset.univ.toList) (fun _ => .refl _) (fun _ => le_rfl)
    (fun _ => by simp) (fun _ => ?_) P D n _ [] [] (by convert cn using 1; funext x; rcases x with _ | _ | _ <;> rfl) (.refl _)).trans_eq
    (by simp [crowded_nil, mixed, pairs, cross])
  have f := free_table H (B := B) _ (Finset.nodup_toList (Finset.univ : Finset (Fin r)))
  rcases hπ with rfl | rfl
  · exact free_congr (l := unif (Fin r → B)) (q := fun v => (unif _).map (·, v)) (fun ψ => by
      simp only [Batch.draws, mean_bind, mean_map]; exact mean_comm ..) fun v => free_map _ (by rw [List.map_map]; exact f)
  · exact free_congr (q := fun t => (unif _).map (t, ·)) (fun ψ => mean_bind ..) fun v => free_map _ (by rw [List.map_map]; exact f)

attribute [-instance] instDecidableEqSum
section
variable (F : Type) (d m : ℕ) [Field F] [Fintype F]
/-- A generation as a batch. -/
def sowing : Batch F (Plant F d) ((Fˣ × F) × (Fin m → F)) (fun c => c.2.1 ⊕ Fin m) (Plant.Reply m) :=
  ⟨fun _ => unif _, fun c => Sum.elim (fun _ => !c.1) fun _ => true,
    fun c i t => i.elim (fun u : c.2.1 => t.1.1 * u + t.1.2) t.2, fun _ t v => (t.1, v ∘ .inl, fun i => (t.2 i, v (.inr i))), by
    rintro c (u | i) x H <;> simp only [mean_unif_prod, Sum.elim_inl, Sum.elim_inr, mean_const]
    · exact mean_le _ fun a _ => by simpa [add_sub_assoc, add_comm, sub_sub_eq_add_sub] using mean_class H (x - a * u)
    · exact mean_coord H i (fun _ => x) fun _ _ => rfl, by
    have sy : ∀ (H : AddSubgroup F) (x y : F), x - y ∈ H ↔ y - x ∈ H := fun H x y => by rw [← neg_sub, neg_mem_iff]
    rintro c (u | i) (u' | j) H ne <;> simp only [mean_unif_prod, Sum.elim_inl, Sum.elim_inr, mean_const]
    · simp only [add_sub_add_right_eq_sub, ← mul_sub, mean_const]
      exact unit_class H (sub_ne_zero.2 fun e => ne (congrArg _ (Subtype.ext e)))
    · exact mean_le _ fun _ _ => mean_le _ fun _ _ => by simp only [sy H (_ + _)]; exact mean_coord H j (fun _ => _) fun _ _ => rfl
    · exact mean_le _ fun _ _ => mean_le _ fun _ _ => mean_coord H i (fun _ => _) fun _ _ => rfl
    · exact mean_coord H i (· j) fun _ _ => Function.update_of_ne (fun e => ne (by rw [e])) ..⟩
variable {F d m}
theorem planted_eq {K Q : Type} {A : Q → Type} [AddCommGroup K] [Fintype K] (inn out : K →+ F) (E : Env Q A) (P : Equiv.Perm F)
    (D : Prog (Q ⊕ Plant F d) (Two A (Plant.Reply m)) Prop) : Transparency.planted E (keyed inn out P) D = (sowing F d m).adv inn out E P D := by
  have i : ∀ c, (sowing F d m).idealLaw c = unif (c.Reply m) := fun c => ext_mean fun ψ => by
    simp only [sowing, Batch.idealLaw, mean_bind, mean_map, mean_unif_prod (α := Fˣ × F), mean_unif_prod (α := c.2.1 → F)]
    refine mean_congr _ fun a _ => ?_
    simp only [← mean_unif_congr (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => F) fun _ => F).symm,
      ← mean_unif_congr (Equiv.sumArrowEquivProdArrow c.2.1 (Fin m) F).symm, mean_unif_prod]
    rw [mean_comm]; rfl
  have r : ∀ c, (sowing F d m).realLaw inn out P c = c.real (keyed inn out P) m := fun c => ext_mean fun ψ => by
    rcases c with ⟨_ | _, U⟩ <;>
      simp [sowing, Batch.realLaw, Plant.real, mean_unif_prod (α := Fˣ × F), Bind.bind, Pure.pure, label, both, Function.comp_def]
  simp only [Transparency.planted, Batch.adv, i, r]; congr! 3 <;> exact funext fun c => by cases c <;> rfl
/-- What a generation draws, once `α` and `β` are fixed. -/
def rest (c : Plant F d) (m : ℕ) (a : Fˣ × F) : PMF (((Fˣ × F) × (Fin m → F)) × (c.2.1 ⊕ Fin m → F)) :=
  (unif (Fin m → F)).bind fun x => (unif _).map ((a, x), ·)
theorem mean_draws (c : Plant F d) (ψ) : mean ((sowing F d m).draws c) ψ = mean (unif (Fˣ × F)) fun a => mean (rest c m a) ψ := by
  simp only [Batch.draws, sowing, rest, mean_bind, mean_unif_prod (α := Fˣ × F)]
/-- The pairs are free. -/
theorem free_pairs {π : F × F → F} (hπ : Batch.IsSide π) (H : AddSubgroup F) (c : Plant F d) (a : Fˣ × F) :
    Free H (rest c m a) (((Finset.univ : Finset (Fin m)).toList.map .inr).map ((sowing F d m).side π c)) := by
  rcases hπ with rfl | rfl
  · exact free_congr (l := unif (c.2.1 ⊕ Fin m → F)) (q := fun v => (unif _).map fun x => ((a, x), v)) (fun ψ => by
      simp only [rest, mean_bind, mean_map]; exact mean_comm ..) fun v => free_map _ (by
        rw [List.map_map, List.map_map]; exact free_table H _ (Finset.nodup_toList _))
  · exact free_congr (q := fun x => (unif _).map ((a, x), ·)) (fun ψ => mean_bind ..) fun v => free_map _ (by
      have := free_table H (B := F) (J := c.2.1 ⊕ Fin m) _ ((Finset.nodup_toList (Finset.univ : Finset (Fin m))).map Sum.inr_injective)
      simp only [List.map_map] at this ⊢; exact this)
theorem perm_sum {U V : Type} [Fintype U] [Fintype V] : (Finset.univ : Finset (U ⊕ V)).toList.Perm
    (Finset.univ.toList.map .inl ++ Finset.univ.toList.map .inr) :=
  (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_append.2 ⟨(Finset.nodup_toList _).map Sum.inl_injective,
    (Finset.nodup_toList _).map Sum.inr_injective, by simp⟩)).2 (by rintro (a | a) <;> simp)
end
theorem tightPlanted : TightPlanted := by
  intro F K Q A d m _ _ _ _ inn out E D q R cq cn
  have cn' := fun o (e : ∀ x, o x = (x matches .inr (.inr _))) => (funext e ▸ cn : Law.Calls o D R)
  simp only [planted_eq]
  refine below fun L L' hL hL' hq => (sowing F d m).load_bound inn out E D (fun c => by simpa using c.2.2) cq
    (cn' _ (by rintro (_ | _ | _) <;> rfl)) (fun s _ π hπ H L hL P => ?_) L L' hL hL' hq
  refine ((sowing F d m).excess_le _ hπ H (d := d) (m := m) hL _ _ (fun _ => perm_sum) (fun c => by simpa using c.2.2) (fun _ => by simp)
    (fun c => free_congr (mean_draws c) (free_pairs hπ H c)) P D R _ [] [] (cn' _ (by rintro (_ | _ | _) <;> rfl)) (.refl _)).trans ?_
  simp only [crowded_nil, mixed, pairs, cross, List.map_nil, List.sum_nil, List.length_nil, zero_add, zero_mul, add_zero]
  gcongr; omega
end Vrf.Transparency.Ideal
