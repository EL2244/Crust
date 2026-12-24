import Vrf.Ring.Statement.Crowd
import Vrf.Ring.Proof.FiguresCode
import Vrf.Ring.Proof.BesideCounts
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Nizk Vrf.Math Vrf.Ideal
section
variable {α γ ι κ Q : Type} {R : Q → Type}
theorem twin_each {T : α → γ → Prop} {U : ι → κ → Prop} {f : ι → Prog Q R α} {f' : κ → Prog Q R γ}
    (e : ∀ a b, U a b → Twin T (f a) (f' b)) {l l'} (i : List.Forall₂ U l l') : Twin (List.Forall₂ T) (forEach l f) (forEach l' f') := by
  induction i with
  | nil => exact .ret .nil
  | cons u _ ih => exact (e _ _ u).bind fun _ _ a => ih.bind fun _ _ b => .ret (.cons a b)
theorem forall₂_filter {T : α → γ → Prop} {p : α → Bool} {p' : γ → Bool} (e : ∀ a b, T a b → p a = p' b) {l l'}
    (i : List.Forall₂ T l l') : List.Forall₂ T (l.filter p) (l'.filter p') := by
  induction i with
  | nil => exact .nil
  | cons u _ ih => rw [List.filter_cons, List.filter_cons, e _ _ u]; split; exacts [.cons u ih, ih]
end
open Scheme in
theorem recutCrowd : RecutCrowd := fun W K X M V Y T _ _ _ _ S β tag U _ A h ht hi => by
  refine ⟨(recut_real_le h fun pk => ((((((Keeps.base _).map _).serve _ _).after _).serve _ _).map _).after _).1 fun ω g x k pk => ?_,
    fun o i k a hh v n m ci cj f => ?_⟩
  · have up' {S : Scheme W K X M V} {α} (l : List S.Sub) (f : S.Sub → S.T.Root → α) :
        (forEach l fun u => f u <$> up (S.base (up (S.T.root u.ring).prog)) : S.Forges U Y _) =
          up (forEach l fun u => f u <$> S.base (up (S.T.root u.ring).prog)) := by
      rw [up, forEach_via]; simp only [via_map]; rfl
    simp only [crowded, fresher, aside, serve_seq, serve_map, via_bind, via_map, bind_map_left, _root_.map_bind, LawfulMonad.bind_assoc,
      forger_member h ht hi, up', Keeps.up_keeps, forEach_via, base_member, via_pure]
    refine (Twin.refl _).bind fun r _ e => e ▸ ?_
    refine (twin_each (U := fun u u' => u' = S.recutSub β tag u) (T := fun u u' => u' = (S.recutSub β tag u.1, u.2)) (fun u _ e => ?_)
      (List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun _ _ => rfl))).bind fun l l' e => ?_
    · subst e
      exact (flat_up ω g _ _ ▸ Twin.refl _ : Twin Eq (onTable _ (up _)) (onTable _ (up _))).map fun _ _ e => e ▸ rfl
    refine (twin_each (U := fun u u' => u' = (S.recutSub β tag u.1, u.2))
      (T := fun u u' => u'.1 = S.recutSub β tag u.1 ∧ (u.2 = true → u'.2 = true)) (fun u _ e => ?_)
      (forall₂_filter (fun _ _ e => e ▸ rfl) e)).bind fun c c' e => .ret ?_
    · subst e
      exact (flat_verify h ω g x ht u.2 u.1.π).map fun _ _ i => ⟨rfl, i⟩
    rintro ⟨y, j, a, b⟩
    refine ⟨y, j.map (S.recutSub β tag), fun u hu => ?_, by rwa [List.flatMap_map, List.map_map]⟩
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
    obtain ⟨⟨_, _⟩, hb, rfl, i⟩ := forall₂_mem e (a w hw).1
    exact ⟨i rfl ▸ hb, (a w hw).2⟩
  · have e := ask_costs (U := U) h ci cj
    refine ⟨fun pk => .map (calls_spare (one_mul a ▸ calls_sum (fun c => ?_) (f.world pk) (f.prove pk))),
      fun pk => .map (calls_spare (calls_sum (fun c => ?_) (f.hash pk) (f.prove pk))),
      fun pk => .map (calls_spare (one_mul v ▸ Prog.Calls.via (fun c => ?_) (f.value pk))),
      fun pk => .map (calls_spare (one_mul n ▸ Prog.Calls.via (fun c => ?_) (f.prove pk))),
      fun pk => leaves_map_iff.2 (leaves_map_iff.2 (leaves_mono (leaves_served (leaves_via (f.short pk) _) _ _) fun l hl => by simpa using hl))⟩ <;>
      rcases c with c | p
    exacts [calls_forges (e c).1, .call_zero rfl _, calls_forges (e c).2.1, .call_zero rfl _, calls_forges (e c).2.2.1, .call_zero rfl _,
      calls_forges (e c).2.2.2, .call_zero rfl _]
open Scheme in
theorem codedCrowd : CodedCrowd := fun S ℓ X M Y _ _ _ W₀ h U A o a hh v n m hn fit => by
  intro R nv h' N N'
  obtain ⟨law, hide⟩ := codedHides S ℓ X M W₀ h
  have u : (U : ℝ) * Fintype.card KeyBits / Fintype.card Block = U / 2 ^ 160 := by
    rw [mapsFit.1, mapsFit.2.1, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat,
      show (2 : ℝ) ^ 320 = 2 ^ 160 * 2 ^ 160 by rw [← pow_add], mul_div_mul_right _ _ (by positivity)]
  have b : A.Fits (fun _ => false) 0 hh v n m :=
    ⟨fun pk => (Prog.Calls.none _ 0).of_le fun x => by rcases x with (x | x | x | x) | x <;> simp [Scheme.Ask.onWorld],
      fit.hash, fit.value, fit.prove, fit.short⟩
  have c := crowdCounts _ _ _ _ _ Y R U A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R.costs_blank R.path_blank law b
  have h1 := hide _ _ _ (((reductionsProper _ _ _ _ _ Y Unit R).2 U).1 _) (zkR_fits c.1) hn
  have h2 := codedExtracts S ℓ X M _ W₀ h (R.crowdExt A) _ _ _ (fun ω k _ => (R.close_spotless ω _
    ((R.spotless_simulated ω _ _).bind fun _ => (Spotless.forEach _ fun _ => (R.spotless_check ω _ _ _).map _).map _)).map _) c.2.1
  have h3 := outnumbered _ _ X M _ Y R U A
  have z : stray R.T (R.crowdStray A) = 0 := tableExact _ _ _ _
  rw [u, z] at h3
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1 h2
  linarith
theorem calledCrowd : CalledCrowd := fun X M Y _ _ _ W₀ u U A o a h v n m hn fit => by
  intro C R A'
  obtain ⟨nv, st⟩ := codeStall.1 X M
  have ci : ∀ s, (R.inst s).prog.Calls o 2 := fun s => ⟨(Bool.toNat_le _).trans (by omega), fun _ => ⟨by
    have := Bool.toNat_le (o (.inl none)); have := Bool.toNat_le (o (.inl (some s.x))); omega, fun _ => trivial⟩⟩
  obtain ⟨h1, h2⟩ := recutCrowd _ _ _ _ _ Y _ R _ _ U A (Code.setup.blocks_exact _ X M u) (Code.setup.tag_plain _ X M W₀) fun _ _ _ => trivial
  have k := codedCrowd _ _ X M Y W₀ Code.small U A' o _ _ v n m hn (h2 o 2 _ a h v n m ci (Code.setup.tag_calls _ X M W₀) fit)
  have := n.cast_nonneg (α := ℝ); have := m.cast_nonneg (α := ℝ)
  simp only [nv, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at k
  exact h1.trans (k.trans (by linarith [figure_add 5 6 3 8 (2 * h) (n + m), (zk_le (x := 2 * h + (90752 + 16) * n + m * (90752 + 16))
    (N := 2 * h + (90752 + 16) * n + m * (90752 + 16) + 2 * n * 90752) (h := 2 * h) (n := n) (m := n + m)
    (by positivity) (by push_cast; linarith) (by push_cast; linarith) st).2,
    (ext_le (N := 2 * h + (90752 + 16) * n + (n + m) * 90752) (h := 2 * h) (n := n + m) (by positivity) (by push_cast; linarith)).2]))
end Vrf.Ring
