import Vrf.Ring.Quantum.Proof.Unbiased
/-! # The counts of the reductions -/
noncomputable section
namespace Vrf.Ring.Owned
open Vrf.Ring.Scheme
open Common Classical Function Vrf.Ideal Vrf.Nizk Vrf.Qrom
open Vrf.Vole (lawCalls_bind lawCalls_mono lawCalls_map counted_leaves counted_via)
section
variable {Q Q' V N B α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem calls_routed {o : Q → Bool} {o' : Q' → Bool} {r : (x : Q) → Prog Q' R' (R x)} (h : ∀ x, Law.Calls o' (r x) (o x).toNat)
    {p : Prog Q R α} {n} (c : Law.Calls o p n) : Law.Calls o' (p.via r) n := by
  induction p generalizing n with
  | ret => trivial
  | draw _ _ ih => exact fun b hb => ih b (c b hb)
  | ask x k ih => exact lawCalls_mono (lawCalls_bind (h x) fun v => ih v (c.2 v)) (by have := c.1; omega)
theorem calls_up {o : Q → Bool} {o' : Q ⊕ Q' → Bool} (h : ∀ z, o' (.inl z) = o z) {p : Prog Q R α} {n} (c : Law.Calls o p n) :
    Law.Calls o' (up p : Prog _ (Two R R') α) n := calls_routed (fun z => Hop.calls_call _ (by rw [h])) c
theorem calls_own {o : Q' → Bool} {o' : Q ⊕ Q' → Bool} (h : ∀ z, o' (.inr z) = o z) {p : Prog Q' R' α} {n} (c : Law.Calls o p n) :
    Law.Calls o' (own p : Prog _ (Two R R') α) n := calls_routed (fun z => Hop.calls_call _ (by rw [h])) c
theorem calls_none (p : Prog Q R α) : Law.Calls (fun _ => false) p 0 := by
  induction p with
  | ret => trivial
  | draw _ _ ih => exact fun b _ => ih b
  | ask _ _ ih => exact ⟨le_rfl, ih⟩
theorem calls_forEach {o : Q → Bool} {f : α → Prog Q R β} (h : ∀ a, Law.Calls o (f a) 1) (l : List α) : Law.Calls o (forEach l f) l.length := by
  induction l with
  | nil => trivial
  | cons a l ih => exact lawCalls_mono (lawCalls_bind (h a) fun _ => lawCalls_map _ ih) (by simp [Nat.add_comm])
open Quantum in
/-- A host with a state, whose answers to messages make no counted call. -/
theorem counted_start {a o : Q → Bool} {a' o' : Q' → Bool} {j q d h} {p : Prog Q R α} (c : Counted a o j q d h p)
    {host : (x : Q) → σ → Prog Q' R' (R x × σ)} (hc : ∀ x s, Law.Calls o' (host x s) (o x).toNat)
    (hf : ∀ x s, a x → ∃ g, Reads a' o' g (if o x then 1 else 0) ∧ host x s = (·, s) <$> g) (μ : PMF σ) :
    Counted a' o' j q d h (sample μ >>= p.serve host) := by
  obtain ⟨B, m, e⟩ := c
  have caps {t : Tree B.S Q R α} {q d h s} (ht : t.Caps o (Reads a o · j) q d h) :
      (t.serve host (fun y s => .ret (y, s)) s).Caps o' (Reads a' o' · j) q d h := by
    induction t generalizing q d h s with
    | ret b => trivial
    | draw p g ih => exact fun b hb => ih b (ht b hb)
    | ask x g ih =>
      exact caps_after.2 (Law.spends_of_calls (hc x s) ht.1 fun r m hm => (ih r.1 (ht.2 r.1)).mono (fun _ u => u) le_rfl le_rfl hm)
    | act m op g ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
    | layer l g t ih => exact ⟨fun x => mul_one j ▸ (Reads.served hf (ht.1 x)).2 s, ht.2.1, ht.2.2.1, ih ht.2.2.2⟩
  refine counted_tree (t := .draw μ fun s => (B.tree ()).serve host (fun y s => .ret (y, s)) s) m.1 (fun s _ => caps (m.2 ()))
    (Prog.Same.right (sample μ) fun s => .trans (Prog.Same.serve e host s) (Prog.Same.of_alike ?_))
  refine .trans ?_ (shadow_serve _ (m.2 ()) (fun g v => (Reads.served hf v).1) _ _)
  exact (congrArg (Alike _) (bind_ret _)).mpr (.refl _)
theorem counted_serve {a o : Q → Bool} {a' o' : Q' → Bool} {j q d h} {p : Prog Q R α} (c : Counted a o j q d h p)
    {host : (x : Q) → σ → Prog Q' R' (R x × σ)} (hc : ∀ x s, Law.Calls o' (host x s) (o x).toNat)
    (hf : ∀ x s, a x → ∃ g, Reads a' o' g (if o x then 1 else 0) ∧ host x s = (·, s) <$> g) (s : σ) :
    Counted a' o' j q d h (p.serve host s) := (counted_start c hc hf (.pure s)).same (Prog.Same.sample_pure s _).symm
theorem counted_run {o : Q → Bool} {j q d h} {A : Talks R V N B α} (κ) (c : Counted first (Sum.elim o fun _ => false) j q d h A) :
    Counted all o j q d h (A.run κ) :=
  counted_serve c (fun | .inl _, _ => ⟨le_rfl, fun _ => trivial⟩ | .inr _, _ => fun _ _ => trivial)
    (fun | .inl x, _, _ => ⟨call x, ⟨rfl, by cases e : o x <;> simp [e], fun _ => trivial⟩, rfl⟩) _
/-- A draw at the start. -/
theorem counted_draw {Ω : Type} (μ : PMF Ω) {a o : Q → Bool} {a' o' : Q' → Bool} {j q d h} {p : Prog Q R α} (c : Counted a o j q d h p)
    {f : Ω → (x : Q) → Prog Q' R' (R x)} (hc : ∀ ω x, Law.Calls o' (f ω x) (o x).toNat)
    (hf : ∀ ω x, a x → Reads a' o' (f ω x) (if o x then 1 else 0)) : Counted a' o' j q d h (sample μ >>= fun ω => p.via (f ω)) := by
  refine ((counted_start c (host := fun x ω => (·, ω) <$> f ω x) (fun x ω => lawCalls_map _ (hc ω x))
    (fun x ω u => ⟨_, hf ω x u, rfl⟩) μ).map Prod.fst).same (.of_eq ?_)
  refine congrArg (Prog.draw μ) (funext fun ω => (?_ : p.via (f ω) = Prod.fst <$> p.serve (fun x ω => (·, ω) <$> f ω x) ω)); clear c
  induction p with
  | ret => rfl
  | draw _ _ ih => exact congrArg (Prog.draw _) (funext ih)
  | ask x k ih =>
    change (f ω x).bind _ = Prog.bind (Prog.bind (_ <$> _) _) _
    rw [Law.map_bind, Law.bind_assoc]; exact congrArg _ (funext ih)
theorem leaves_serve {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) :
    Leaves P (Prod.fst <$> p.serve host s) := by
  induction p generalizing s with
  | ret => exact l
  | draw _ _ ih => exact fun b => ih b (l b) s
  | ask x k ih =>
    change Leaves P (((host x s).bind _).bind _)
    rw [Law.bind_assoc]; exact Hop.leaves_bind (Hop.leaves_true _) fun r _ => ih r.1 (l _) r.2
end
theorem onLast_eq {G P E : Type} : (onLast : (G ⊕ P) ⊕ E → Bool) = Sum.elim second fun _ => false :=
  funext fun | .inl (.inl _) | .inl (.inr _) | .inr _ => rfl
section
variable {W : Ideal.World} {K X M V Y N B α : Type} {S : Scheme W K X M V} (L : S.Listed) [Fintype K] [Nonempty K]
omit [Fintype K] [Nonempty K] in
theorem calls_pub {o : (W.Z ⊕ S.Z) → Bool} (h : ∀ z, o (.inl z) = false) (p : Prog W.Z W.R α) : Law.Calls o (up p : S.Base α) 0 :=
  calls_up h (calls_none p)
theorem _root_.Vrf.Ring.Scheme.Listed.pick_calls {nv} (h : ∀ s π, Law.Calls all (S.Γ.verify s π) nv) (u₀) (l : List (L.vrf Y).Claim) :
    Law.Calls second (L.pick u₀ l) (l.length * nv) := by
  refine lawCalls_mono ?_ (Nat.mul_le_mul_right nv (List.length_filterMap_le L.sub l))
  rw [Listed.pick]
  induction l.filterMap L.sub with
  | nil => trivial
  | cons u l ih =>
    refine lawCalls_mono (lawCalls_bind (calls_pub (fun _ => rfl) _) fun _ => lawCalls_bind (calls_pub (fun _ => rfl) _) fun _ =>
      lawCalls_bind (b := l.length * nv) (calls_own (fun _ => rfl) (h ..)) fun _ => ?_)
      (by simp only [List.length_cons]; exact le_of_eq (by ring))
    split_ifs <;> [trivial; exact ih]
theorem _root_.Vrf.Ring.Scheme.Listed.check_calls (c : (L.vrf Y).Claim) : Law.Calls second ((L.vrf Y).check c) 1 := by
  have z {α} (p : S.Base α) : Law.Calls second (up p : Prog _ (S.Hashes Y) α) 0 :=
    calls_up (fun _ => rfl) (calls_none p)
  obtain ⟨l, x, m, π⟩ := c
  simp only [Core.Ring.check]
  rcases L.ring l with _ | g
  · trivial
  rcases π with _ | ⟨v, π⟩
  · trivial
  refine lawCalls_bind (a := 0) (b := 1) (z _) fun _ => lawCalls_bind (a := 0) (b := 1) (z _) fun b => ?_
  split_ifs <;> [exact ⟨le_rfl, fun _ => trivial⟩; trivial]
theorem _root_.Vrf.Ring.Scheme.Listed.rings_length {c} (h : ∀ l, ∀ g ∈ L.ring l, (S.T.keys g).length ≤ c) (l : List (L.vrf Y).Claim) :
    (L.rings l).length ≤ l.length * c := by
  refine le_trans ?_ (Nat.mul_le_mul_right c (List.length_filterMap_le L.sub l))
  rw [Listed.rings, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ c fun n hn => ?_).trans (by simp)
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hn
  obtain ⟨a, -, e⟩ := List.mem_filterMap.1 hu
  obtain ⟨g, hg, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 e
  simpa using h _ g hg
end
theorem qLifts : QLifts := by
  intro W K X M V Y N B _ _ S L j q d h n nv c
  refine ⟨fun A => ⟨fun u₀ hv sh ct => ?_, fun o hc sh ct => ?_⟩, fun A => ⟨fun sh ct => ?_,
    fun β o => ⟨fun ct => (counted_run β ct).map _, fun sh => leaves_serve sh _ _⟩⟩⟩
  · have : Inhabited (S.St × S.Pf) := ⟨u₀⟩
    have := (counted_leaves (f := fun l => up (L.pick u₀ l)) ct sh fun l hl => calls_up
      (fun | .inl _ | .inr _ => rfl) (lawCalls_mono (L.pick_calls hv u₀ l) (Nat.mul_le_mul_right nv hl))).via
      (f := toWide) (a' := all) (o' := second) (k := 1) fun | .inl (.inl _) | .inl (.inr _) | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩
    rwa [mul_one, one_mul] at this
  · have := ct.via (f := toSide) (a' := all) (o' := Sum.elim o fun _ => false) (k := 1) fun
      | .inl (.inl z) => ⟨rfl, by cases e : o z <;> simp [e, onWorld], fun _ => trivial⟩
      | .inl (.inr _) | .inr _ => ⟨rfl, le_rfl, fun _ => trivial⟩
    rw [mul_one, one_mul] at this
    have lv := Normal.leaves_via sh (toSide (S := S) (Y := Y))
    refine ⟨⟨this.map _, Hop.leaves_bind lv fun l hl => (L.rings_length hc l).trans (Nat.mul_le_mul_right c hl)⟩,
      this.map _, Hop.leaves_bind lv fun l hl => ?_⟩
    have a := (L.rings_length hc l).trans (Nat.mul_le_mul_right c hl)
    have b := (List.length_filterMap_le L.sub l).trans hl
    change List.length _ ≤ _
    rw [List.length_append, List.length_map, Nat.mul_succ]; omega
  · have cj : Counted first onLast j q d (h + n) (L.judged A) := counted_leaves ct sh fun l hl => calls_up (o := second)
      (fun | .inl _ | .inr _ => rfl)
      (lawCalls_mono (lawCalls_map _ (calls_forEach (fun c => lawCalls_map _ (L.check_calls c)) l)) hl)
    refine counted_draw W.μ cj (fun ω c => ?_) fun ω c u => ?_
    · rcases c with ((z | z) | a) | m
      exacts [trivial, ⟨le_rfl, fun _ => trivial⟩, by
        rw [asPlayer]; cases S.holder ω a <;> exact ⟨Bool.toNat_le _, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
    · rcases c with ((z | z) | a) | m
      exacts [trivial, ⟨rfl, le_rfl, fun _ => trivial⟩, by
        rw [asPlayer]; cases S.holder ω a <;> exact ⟨rfl, Bool.toNat_le _, fun _ => trivial⟩, nomatch u]
end Vrf.Ring.Owned
