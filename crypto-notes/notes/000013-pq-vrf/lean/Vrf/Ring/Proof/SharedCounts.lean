import Vrf.Ring.Statement.Shared
import Vrf.Ring.Proof.HonestCounts
/-! # The calls of the reductions from the shared games -/
noncomputable section
namespace Vrf.Ring
open Common Classical Function Vrf.Ideal Vrf.Nizk
namespace Scheme
variable {W : Ideal.World} {K X M V Y α : Type} {S : Scheme W K X M V} (L : S.Listed) {U : ℕ} [Fintype K] [Nonempty K]
theorem Listed.relay_calls (m : S.Ask U ⊕ X × V → Bool) (cv co cp c : ℕ) {r t : ℕ} {pk}
    (hr : ∀ g, (S.T.root g).prog.Calls (fun z => m (.inl (.world z))) r)
    (ht : ∀ l v, (L.path l v).prog.Calls (fun z => m (.inl (.world z))) t)
    (hv : ∀ i x, (m (.inl (.value i x))).toNat ≤ cv) (ho : ∀ a, (m (.inr a)).toNat ≤ co)
    (hp : ∀ i g p x y, (m (.inl (.prove i g p x y))).toNat ≤ cp) (c₁ : cv + co ≤ c) (c₂ : r + (t + cp) ≤ c)
    {P : Prog _ (Two (S.Hashes Y) ((L.vrf Y).system U false).Reply) α}
    {m' : _ → Bool} {a n : ℕ} (h₁ : P.Calls m' a) (h₂ : P.Calls second n) (e₁ : ∀ z, m (.inl (.world z)) = m' (.inl (.inl (.inl z))))
    (e₂ : ∀ z, m (.inl (.hash z)) = m' (.inl (.inl (.inr z)))) (e₃ : ∀ z, m (.inr z) = m' (.inl (.inr z))) :
    (P.via (L.relay pk)).Calls m (a + c * n) := by
  refine calls_via_pair (fun x => ?_) h₁ h₂
  rcases x with ((z | z) | a) | e | ⟨i, l, x, y, a⟩ | i | p
  · exact (calls_up' (.call _)).mono (by simp [e₁])
  · exact (calls_up' (.call _)).mono (by simp [e₂])
  · exact (Prog.Calls.call _).mono (by simp [e₃])
  · exact (calls_up' ((Prog.Calls.call _).mono (hv ..))).bind_le (fun v => ((Prog.Calls.call _).mono (ho _)).map) (by simp; omega)
  · refine Prog.Calls.mono (a := r + (t + (cp + 0))) (Prog.Calls.ite (Prog.Calls.map ?_) trivial) (by simp; omega)
    rcases L.ring l with _ | g
    · trivial
    · exact calls_up' ((calls_base (calls_up' (hr g))).bind fun root => (calls_base (calls_up' (ht ..))).bind
        fun p => ((Prog.Calls.call (o := fun z => m (.inl z)) (Ask.prove i root p x y)).mono (hp i root p x y)).bind fun _ => .pure _ 0)
  · trivial
theorem Listed.relay_out {pk} {P : Prog _ (Two (S.Hashes Y) ((L.vrf Y).system U false).Reply) α} {q n : ℕ}
    (h₁ : P.Calls onOut q) (h₂ : P.Calls second n) : (P.via (L.relay pk)).Calls second (q + n) := by
  simpa using L.relay_calls second 0 1 0 1 (r := 0) (t := 0) (fun _ => .none _ _) (fun _ _ => .none _ _) (fun _ _ => le_rfl)
    (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) le_rfl zero_le_one h₁ h₂ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
theorem Listed.framer_calls {m : S.Ask U ⊕ X × V → Bool} {r k : ℕ} {pk} {d : S.Forgery U} {A} (h : ((A pk).via (L.relay pk)).Calls m k)
    (hr : ∀ g, (S.T.root g).prog.Calls (fun z => m (.inl (.world z))) r) : (L.toFramer (Y := Y) d A pk).Calls m (k + r) := by
  refine h.bind fun c => ?_
  rcases L.sub c.2.2 with _ | u
  · trivial
  · exact (calls_up' (calls_base (calls_up' (hr _)))).map
theorem Listed.played_calls [Fintype Y] [Nonempty Y] {o : W.Z → Bool} {f i w r t a n : ℕ} (c : S.Costs o f i w r)
    (ht : ∀ l v, (L.path l v).prog.Calls o t) {A : ((L.vrf Y).system U false).Player α}
    {m' : _ → Bool} (h₁ : ∀ pk, (A pk).Calls m' a) (h₂ : ∀ pk, (A pk).Calls second n) (e : ∀ z, m' (.inl (.inl (.inl z))) = o z) :
    (L.played A).Calls o (U * f + a + n * (r + 2 * f + t + i + w)) := by
  refine calls_aside _ (calls_aside _ (Prog.Calls.bind_le (a := U * f) (b := a + (r + 2 * f + t + i + w) * n + 0)
    (Prog.Calls.each (a := f) fun _ => Prog.Calls.sample_bind fun k => (calls_up' (calls_up' (c.F ..))).map).map.map
    (fun y => Prog.Calls.bind ?_ fun _ => trivial) (le_of_eq (by ring))))
  have := Prog.Calls.serve_sum (o' := Sum.elim (Sum.elim o fun _ => false) fun _ => false) Finset.univ
    ![m', second] ![1, r + 2 * f + t + i + w] (h := ((L.vrf Y).system U false).host)
    (fun x s => ?_) (p := A y.1) (m := ![a, n]) (fun i _ => by fin_cases i; exacts [h₁ _, h₂ _]) y.2
  · exact this.mono (by simp)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rcases x with ((z | z) | a) | e | ⟨j, l, x, m, a⟩ | j | p
  · exact (Prog.Calls.call _).map.mono (by simp [e])
  · exact (Prog.Calls.call _).map.mono (by simp)
  · exact (Prog.Calls.call _).map.mono (by simp)
  · exact ((calls_up' (calls_up' (c.F ..))).bind_le (b := 0) (fun _ => (Prog.Calls.call _).map) (by simp; omega)).map
  · refine Prog.Calls.map (Prog.Calls.mono (a := r + (f + (t + (f + (i + (w + 0))))))
      (Prog.Calls.ite (Prog.Calls.map (Prog.Calls.map ?_)) trivial) (by simp; omega))
    rcases L.ring l with _ | g
    · trivial
    · exact calls_up' ((calls_up' (c.root _)).bind fun _ => (calls_up' (c.F ..)).bind fun _ => (calls_up' (ht ..)).bind fun _ =>
        (calls_up' (c.F ..)).bind fun _ => Prog.Calls.map ((calls_up' (c.inst _)).bind fun _ => (calls_up' (c.wit ..)).bind
          fun _ => Ring.calls_own ..))
  · trivial
theorem Listed.request_calls [Fintype Y] [Nonempty Y] {m : S.Ask U → Bool} {r t k : ℕ} {pk} {d : S.Request U} {A}
    (h : (L.toValues (Y := Y) A pk).Calls m k) (hr : ∀ g, (S.T.root g).prog.Calls (fun z => m (.world z)) r)
    (ht : ∀ l v, (L.path l v).prog.Calls (fun z => m (.world z)) t) : (L.toRequest d A pk).Calls m (k + (r + t)) := by
  refine h.bind fun c => ?_
  rcases L.ring c.2.1 with _ | g
  · trivial
  · exact (calls_base (calls_up' (hr _))).bind fun _ => (calls_base (calls_up' (ht ..))).map
end Scheme
open Scheme
theorem playedCounts : PlayedCounts := fun W K X M V Y _ _ _ _ S L U o f i w r t a h q n m c cost ht =>
  ⟨fun A hc short h₁ h₂ h₃ => ⟨Prog.Calls.map (calls_via (fun x => by rcases x with (z | z) | a <;> exact .call _) h₁),
      Prog.Calls.map (calls_via (fun x => by rcases x with (z | z) | a <;> exact .call _) h₂),
      Prog.Calls.map (calls_via (fun x => by rcases x with (z | z) | a <;> exact .call _) h₃),
      Prog.Calls.map (calls_via_none (fun x => by rcases x with (z | z) | a <;> exact .call _) _ _),
      leaves_map (leaves_via short _) fun l hl => ⟨(List.length_filterMap_le ..).trans hl, fun u hu => by
        obtain ⟨c, -, e⟩ := List.mem_filterMap.1 hu
        obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 e
        exact hc _ g hg⟩⟩,
    fun _ _ _ fit => (L.played_calls cost ht (fun pk => (fit pk).1) (fun pk => (fit pk).2) fun _ => rfl).map,
    fun _ fit => (L.played_calls cost ht (fun pk => (fit pk).1) (fun pk => (fit pk).2) fun _ => rfl).bind fun _ =>
      (Prog.Calls.each fun _ => cost.F ..).bind (b := 0) fun _ => trivial,
    fun _ _ _ fit => ⟨fun pk => L.request_calls (fit.world pk) cost.root ht,
      fun pk => L.request_calls (r := 0) (t := 0) (fit.hash pk) (fun _ => .none _ _) fun _ _ => .none _ _,
      fun pk => L.request_calls (r := 0) (t := 0) (fit.value pk) (fun _ => .none _ _) fun _ _ => .none _ _,
      fun pk => L.request_calls (r := 0) (t := 0) (fit.prove pk) (fun _ => .none _ _) fun _ _ => .none _ _⟩⟩
theorem Scheme.Listed.relay_all {W : Ideal.World} {K X M V Y α : Type} [Fintype K] [Nonempty K] {S : Scheme W K X M V} (L : S.Listed)
    {U : ℕ} {o : W.Z → Bool} {r t a h q n : ℕ} (hr : ∀ g, (S.T.root g).prog.Calls o r) (ht : ∀ l v, (L.path l v).prog.Calls o t) (pk)
    {A : Prog _ (Two (S.Hashes Y) ((L.vrf Y).system U false).Reply) α}
    (h₁ : A.Calls (fun | .inl (.inl (.inl z)) => o z | _ => false) a) (h₂ : A.Calls (· matches .inl (.inl (.inr _))) h)
    (h₃ : A.Calls onOut q) (h₄ : A.Calls second n) : let P := A.via (L.relay pk)
    P.Calls (Sum.elim (Ask.onWorld o) fun _ => false) (a + n * (r + t)) ∧ P.Calls (Sum.elim Ask.onHash fun _ => false) h ∧
    P.Calls (Sum.elim Ask.onValue fun _ => false) n ∧ P.Calls (Sum.elim Ask.onProve fun _ => false) n ∧ P.Calls second (q + n) := by
  refine ⟨?_, ?_, ?_, ?_, L.relay_out h₃ h₄⟩
  · simpa [mul_comm] using L.relay_calls (Sum.elim (Ask.onWorld o) fun _ => false) 0 0 0 (r + t) hr ht (fun _ _ => le_rfl)
      (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) (by omega) (by omega) h₁ h₄ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  · simpa using L.relay_calls (Sum.elim Ask.onHash fun _ => false) 0 0 0 0 (r := 0) (t := 0) (fun _ => .none _ _)
      (fun _ _ => .none _ _) (fun _ _ => le_rfl)
      (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) le_rfl le_rfl h₂ h₄ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  · simpa using L.relay_calls (Sum.elim Ask.onValue fun _ => false) 1 0 0 1 (r := 0) (t := 0) (fun _ => .none _ _)
      (fun _ _ => .none _ _) (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) le_rfl zero_le_one
      (Prog.Calls.none _ 0) h₄ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  · simpa using L.relay_calls (Sum.elim Ask.onProve fun _ => false) 0 0 1 1 (r := 0) (t := 0) (fun _ => .none _ _)
      (fun _ _ => .none _ _) (fun _ _ => le_rfl) (fun _ => le_rfl) (fun _ _ _ _ _ => le_rfl) zero_le_one le_rfl
      (Prog.Calls.none _ 0) h₄ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
theorem sharedCounts : SharedCounts := fun W K X M V Y _ _ _ _ S L U o r t a h q n d hr ht => by
  intro Fits
  have all {α : Type} (A : ((L.vrf Y).system U false).Player α) (f : Fits A) (pk) :=
    L.relay_all hr ht pk (f pk).1 (f pk).2.1 (f pk).2.2.1 (f pk).2.2.2
  refine ⟨fun α A f => ⟨fun pk => calls_aside _ (all A f pk).1, fun pk => calls_aside _ (all A f pk).2.1,
      fun pk => calls_aside _ (all A f pk).2.2.1, fun pk => calls_aside _ (all A f pk).2.2.2.1⟩,
    fun A f => ⟨fun pk => (all A f pk).1.map, fun pk => (all A f pk).2.1.map, fun pk => (all A f pk).2.2.1.map,
      fun pk => (all A f pk).2.2.2.1.map, fun pk => (all A f pk).2.2.2.2.map⟩,
    fun A f => ⟨fun pk => L.framer_calls (all A f pk).1 hr, fun pk => L.framer_calls (r := 0) (all A f pk).2.1 fun _ => .none _ _,
      fun pk => L.framer_calls (r := 0) (all A f pk).2.2.1 fun _ => .none _ _,
      fun pk => L.framer_calls (r := 0) (all A f pk).2.2.2.1 fun _ => .none _ _,
      fun pk => L.framer_calls (r := 0) (all A f pk).2.2.2.2 fun _ => .none _ _⟩⟩
end Vrf.Ring
