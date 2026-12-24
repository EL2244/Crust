import Vrf.Vole.AesHide.Proof.Model
/-! # Counts of calls -/
noncomputable section
namespace Vrf.Vole.Cipher
open Classical Common Nizk Gadget Shape Fintype Finset Function

/-- The program draws nothing and makes at most k marked calls. -/
structure Cost {Z α : Type} {V : Z → Type} (o : Z → Bool) (p : Prog Z V α) (k : ℕ) : Prop where
  (plain : NoDraw p) (calls : p.Calls o k)
namespace Cost
variable {Z α β ι : Type} {V : Z → Type} {o : Z → Bool} {p p' : Prog Z V α} {a b : ℕ}
theorem mono (h : Cost o p a) (l : a ≤ b) : Cost o p b := ⟨h.1, h.2.mono l⟩
theorem pure (x : α) (k : ℕ) : Cost o (Pure.pure x : Prog Z V α) k := ⟨trivial, trivial⟩
theorem bind {f : α → Prog Z V β} (h : Cost o p a) (h' : ∀ x, Cost o (f x) b) : Cost o (p >>= f) (a + b) :=
  ⟨noDraw_bind h.1 fun x => (h' x).1, h.2.bind fun x => (h' x).2⟩
theorem last {f : α → β} (h : Cost o p a) : Cost o (p >>= fun x => Pure.pure (f x)) a := h.bind (b := 0) fun _ => pure _ _
theorem map {f : α → β} (h : Cost o p a) : Cost o (f <$> p) a := ⟨noDraw_map f h.1, h.2.map⟩
theorem call (z : Z) (h : (o z).toNat ≤ a) : Cost o (Common.call z : Prog Z V (V z)) a := ⟨noDraw_call z, (Prog.Calls.call z).mono h⟩
theorem ite {c : Prop} [Decidable c] (h : Cost o p a) (h' : Cost o p' a) : Cost o (if c then p else p') a := by split <;> assumption
theorem all [Fintype ι] {f : ι → Prog Z V α} (h : ∀ i, Cost o (f i) a) : Cost o (all f) (card ι * a) :=
  ⟨noDraw_all fun i => (h i).1, calls_all fun i => (h i).2⟩
theorem allD {β : ι → Type} [Fintype ι] {f : (i : ι) → Prog Z V (β i)} {a : ι → ℕ} (h : ∀ i, Cost o (f i) (a i)) :
    Cost o (allD f) (∑ i, a i) := ⟨noDraw_allD fun i => (h i).1, calls_allD_sum fun i => (h i).2⟩
end Cost
theorem card_Idx (n : ℕ) : card (Idx n) = 2 ^ (n + 1) := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]

variable {P : Params}
/-- The salt and the links of the chain. -/
def linked : Z P → Bool
  | .inl (.salt _) => true | .inl (.first ..) => true | .inl (.second ..) => true | .inl (.third ..) => true | _ => false
theorem linked_of_hit (e : Σ z, V P z) (D : Log (V P)) (h : Hit e D) : linked e.1 := by
  obtain ⟨d, hd, -⟩ := h.2
  rcases e with ⟨(_ | _ | _ | _ | _ | _ | _) | _, v⟩ <;> first | rfl | exact absurd hd (by simp [digest])
variable {o : Z P → Bool} {a : ℕ} (ha : ∀ z, linked z = false → (o z).toNat ≤ a)
theorem cost_hash (z : Pt P) : Cost o (hash z) 1 := .call _ (Bool.toNat_le _)
include ha
theorem cost_aes256 (k x) : Cost o (aes256 k x) a := .call _ (ha _ rfl)
theorem cost_aes128 (k x) : Cost o (aes128 k x) a := .call _ (ha _ rfl)
theorem cost_under (σ k x) : Cost o (under σ k x) (2 * a) := by
  refine .mono (a := a + a) ?_ (by omega)
  exact .bind (cost_aes256 ha σ k) fun _ => cost_aes128 ha ..
theorem cost_node (σ i n j s) : Cost o (node P σ i n j s) (2 * a) := (cost_under ha ..).map
theorem cost_lane (x) : Cost o (hash (.lane x)) a := .call _ (ha _ rfl)
theorem cost_delta (h i) : Cost o (hash (.delta h i)) a := .call _ (ha _ rfl)
theorem cost_split (σ i n skip x) : Cost o (split (node P σ i) n skip x) (2 ^ (n + 1) * (2 * a)) := by
  rw [← card_Idx]; exact Cost.last (Cost.all fun _ => .ite (.pure _ _) (cost_node ha ..))
theorem cost_regrowTree (σ i) : ∀ n hid sib, Cost o (regrowTree (node P σ i) n hid sib) (2 ^ (n + 1) * (2 * a))
  | 0, _, _ => .pure _ _
  | n + 1, _, _ => by
    refine .mono (a := 2 ^ (n + 1) * (2 * a) + 2 ^ (n + 1) * (2 * a)) ?_ (le_of_eq (by ring))
    exact Cost.last (.bind (cost_regrowTree σ i n _ _) fun _ => cost_split ha ..)
theorem cost_leaf (σ i j s) : Cost o (leaf P σ i j s) ((blocks P i + 1) * (2 * a)) := by
  refine .mono (a := 2 * a + card (Fin (blocks P i)) * (2 * a)) ?_ (le_of_eq (by rw [Fintype.card_fin]; ring))
  exact .bind (cost_under ha ..) fun _ => .last (.all fun _ => cost_under ha ..)
variable (P) in
/-- The calls for the inner nodes, for the leaves, and from the leaves to the last digest. -/
def nodeCalls : ℕ := ∑ i, 2 ^ (P.G.n i + 2)
variable (P) in
def leafCalls : ℕ := ∑ i, 2 ^ (P.G.n i + 2) * (blocks P i + 1)
variable (P) in
def chainCalls : ℕ := 8 + 4 * (128 + P.tl + P.dm + P.nq) + P.nh
theorem cost_trees (σ c) (x : Open P) :
    Cost o (allD fun i => regrowTree (node P σ i) (P.G.n i) (part c i) fun t => x ⟨i, t⟩) (nodeCalls P * a) :=
  (Cost.allD fun i => cost_regrowTree ha σ i _ _ _).mono (by
    rw [nodeCalls, sum_mul]; exact le_of_eq (sum_congr rfl fun i _ => by ring))
theorem cost_leaves (σ) (c : P.G.Chal) (hid : Fin P.G.τ → P.S.Com) (s : P.S.Leaves P.S.Seed) :
    Cost o (allD fun x : Σ i, Idx (P.G.n i) => if x.2 = part c x.1 then pure (hid x.1, 0, 0) else (ops P).leaf σ x.1 x.2 (s x.1 x.2))
      (leafCalls P * a) :=
  (Cost.allD fun x => .ite (.pure _ _) (cost_leaf ha ..)).mono (by
    rw [leafCalls, sum_mul, Fintype.sum_sigma]
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    simp only [sum_const, card_univ, card_Idx, smul_eq_mul]; ring)
theorem cost_label (σ f e l) : Cost o ((ops P).hash σ f e l) (4 * a) := by
  refine .mono (a := 2 * a + 2 * a) ?_ (by omega)
  exact .bind (cost_under ha ..) fun _ => .last (cost_under ha ..)
theorem cost_first (s σ f m) : Cost o ((chain P).first s σ f m) (8 * a + 1) := by
  refine .mono (a := card (Fin 8) * a + 1) ?_ (by rw [Fintype.card_fin])
  exact .bind (.all fun _ => cost_lane ha _) fun _ => cost_hash _
theorem cost_one (h) : Cost o ((chain P).one h) (4 * (128 + P.tl + P.dm + P.nq) * a) := by
  have : card P.R.NQ = P.nq := Fintype.card_fin _
  refine .mono (a := card (Fin 4 × P.R.Col) * a) (.map (.all fun _ => cost_aes256 ha ..)) ?_
  simp; exact Nat.mul_le_mul_right _ (by omega)
theorem cost_chi (h) : Cost o ((chain P).chi h) (P.nh * a) :=
  (Cost.all fun _ => (cost_aes256 ha ..).map).mono (by rw [show card P.R.NH = P.nh from Fintype.card_fin _])
theorem cost_last (h i) : Cost o ((chain P).last h i) (2 * a) := by
  refine .mono (a := a + a) ?_ (by omega)
  exact .bind (cost_aes256 ha ..) fun _ => .ite (cost_delta ha ..).map (.pure _ _)
theorem cost_recover (σ) (π : Proof (ops P)) : Cost o ((ops P).recover σ π) ((nodeCalls P + leafCalls P + 4 * card P.G.E) * a) := by
  refine .mono (a := nodeCalls P * a + (leafCalls P * a + card P.G.E * (4 * a))) ?_ (le_of_eq (by ring))
  refine .bind (cost_trees ha σ π.later.c π.opening).map fun x => ?_
  cases x with
  | none => exact .pure _ _
  | some s => exact .bind (cost_leaves ha σ _ _ s) fun _ => .last (.all fun _ => cost_label ha ..)
theorem cost_labels (σ) (π : Proof (ops P)) : Cost o ((ops P).labels σ π) ((nodeCalls P + leafCalls P) * a) := by
  refine .mono (a := nodeCalls P * a + leafCalls P * a) ?_ (le_of_eq (by ring))
  refine .bind (cost_trees ha σ π.later.c π.opening).map fun x => ?_
  cases x with
  | none => exact .pure _ _
  | some s => exact .last (cost_leaves ha σ _ _ s)
theorem cost_replay (s σ f q π) : Cost o ((chain P).replay s σ f q π) (chainCalls P * a + 3) := by
  refine .mono (a := 8 * a + 1 + (4 * (128 + P.tl + P.dm + P.nq) * a + (1 + (0 + (P.nh * a + 1))))) ?_
    (le_of_eq (by rw [chainCalls]; ring))
  refine .bind (cost_first ha ..) fun _ => .bind (cost_one ha _) fun _ => ?_
  refine .bind (cost_hash _) fun _ => .bind (.pure _ _) fun _ => ?_
  exact .bind (cost_chi ha _) fun _ => cost_hash _
theorem cost_verify (s) (π : Proof (ops P)) :
    Cost o ((ops P).verify s π) ((nodeCalls P + leafCalls P + 4 * card P.G.E + chainCalls P + 2) * a + 4) := by
  refine .mono (a := 1 + ((nodeCalls P + leafCalls P + 4 * card P.G.E) * a + (chainCalls P * a + 3 + 2 * a))) ?_ (le_of_eq (by ring))
  refine .bind (cost_hash _) fun σ => .bind (cost_recover ha σ π) fun x => ?_
  cases x with
  | none => exact .pure _ _
  | some y => exact .bind (cost_replay ha ..) fun _ => .last (cost_last ha ..)
theorem cost_look (x σ c s d) : Cost o ((ops P).look x σ c s d) ((leafCalls P + 4 * card P.G.E + chainCalls P) * a + 3) := by
  refine .mono (a := leafCalls P * a + (card P.G.E * (4 * a) +
    (8 * a + 1 + (4 * (128 + P.tl + P.dm + P.nq) * a + (1 + (0 + (P.nh * a + 1))))))) ?_ (le_of_eq (by rw [chainCalls]; ring))
  refine .bind (cost_leaves ha σ c d.2.2.1 s) fun _ => .bind (.all fun _ => cost_label ha ..) fun _ => ?_
  refine .bind (cost_first ha ..) fun _ => .bind (cost_one ha _) fun _ => ?_
  refine .bind (cost_hash _) fun _ => .bind (.pure _ _) fun _ => ?_
  exact .bind (cost_chi ha _) fun _ => .last (cost_hash _)
theorem cost_note (σ π) : Cost o ((faker P).note σ π) ((nodeCalls P + leafCalls P + keys P) * a) := by
  refine .mono (a := (nodeCalls P + leafCalls P) * a + (∑ i, card (Fin (P.G.n i)) * a + (∑ i, card (Fin (blocks P i + 1)) * a +
    card (P.G.E × Fin 2) * a))) ?_ ?_
  · refine .bind (cost_labels ha σ π) fun _ => .bind (.allD fun _ => .all fun _ => cost_aes256 ha ..) fun _ => ?_
    exact .bind (.allD fun _ => .all fun _ => cost_aes256 ha ..) fun _ => .last (.all fun _ => cost_aes256 ha ..)
  · simp only [keys, Fintype.card_fin, Fintype.card_prod, add_mul, sum_mul, add_assoc (P.G.n _), sum_add_distrib]
    exact le_of_eq (by ring)
theorem cost_rest (s w x i c) :
    Cost o (rest s w x i c) ((2 * (nodeCalls P + leafCalls P) + 4 * card P.G.E + chainCalls P + keys P) * a + 4) := by
  refine .mono (a := 1 + (nodeCalls P * a + ((leafCalls P + 4 * card P.G.E + chainCalls P) * a + 3 +
    (nodeCalls P + leafCalls P + keys P) * a))) ?_ (le_of_eq (by ring))
  refine .bind (cost_hash _) fun σ => .bind (cost_trees ha σ c x.2.1) fun _ => ?_
  exact .bind (cost_look ha ..) fun _ => .last (cost_note ha ..)
omit ha

theorem tree_calls : nodeCalls P + leafCalls P = ∑ i, 2 ^ (P.G.n i + 2) * (blocks P i + 2) := by
  rw [nodeCalls, leafCalls, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
theorem cost_verify_any (s) (π : Proof (ops P)) : Cost (fun _ => true) ((ops P).verify s π) (nvHide P) :=
  (cost_verify (a := 1) (fun _ _ => le_rfl) s π).mono (by rw [tree_calls, nvHide, chainCalls]; omega)
theorem cost_rest_any (s : P.St) (w x i c) : Cost (fun _ => true) (rest s w x i c) (2 * nvHide P) :=
  (cost_rest (a := 1) (fun _ _ => le_rfl) s w x i c).mono (by rw [tree_calls, nvHide, chainCalls]; omega)
theorem cost_rest_linked (s : P.St) (w x i c) : Cost linked (rest s w x i c) 4 :=
  (cost_rest (a := 0) (fun _ h => by simp [h]) s w x i c).mono (by simp)
attribute [local irreducible] fake
theorem calls_fake_of {k : ℕ} (s : P.St) (w) (h : ∀ x i c, Cost o (rest s w x i c) k) : Law.Calls o (fake s w) k := by
  unfold fake
  generalize unif (Drawn P) = l, (faker P).found = F
  refine Prog.Calls.law (Prog.Calls.sample_bind fun x => ?_)
  split
  · trivial
  · exact (h ..).2.map
theorem calls_verify (s) (π : Proof (ops P)) : Law.Calls (fun _ => true) ((ops P).verify s π) (nvHide P) := (cost_verify_any s π).2.law
theorem calls_fake (s : P.St) (w) : Law.Calls (fun _ => true) (fake s w) (2 * nvHide P) := calls_fake_of s w (cost_rest_any s w)
theorem calls_fake_linked (s : P.St) (w) : Law.Calls linked (fake s w) 4 := calls_fake_of s w (cost_rest_linked s w)
theorem noDraw_verify (s) (π : Proof (ops P)) : NoDraw ((ops P).verify s π) := (cost_verify_any s π).1
theorem noDraw_rest (s : P.St) (w x i c) : NoDraw (rest s w x i c) := (cost_rest_any s w x i c).1
theorem noDraw_search {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (h reveal)
    (hl : ∀ i, NoDraw (O.C.last h i)) (hr : ∀ c, NoDraw (reveal c)) (l) : NoDraw (O.search h reveal l) := by
  induction l with
  | nil => trivial
  | cons i l ih =>
    refine noDraw_bind (hl i) fun x => ?_
    cases x with
    | none => exact ih
    | some c => exact noDraw_ite ih (noDraw_bind (hr c) fun y => by cases y; exacts [ih, trivial])
theorem noDraw_rounds {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z Salt F : Type} {V : Z → Type} (C : Chain R V Salt F)
    (h : ∀ k d, NoDraw (C.ask k d)) (h' : ∀ k d m, NoDraw (C.next k d m)) : ∀ k a d l, NoDraw (C.rounds k a d l)
  | 0, _, _, _ => trivial
  | k + 1, _, _, _ => noDraw_bind (h ..) fun _ => noDraw_bind (h' ..) fun _ => noDraw_rounds C h h' k ..
theorem noDraw_prove_of {S : Shape} {R : Rel S.K S.Wit S.Pad} {Z : Type} {V : Z → Type} (O : Ops R Z V) (x w)
    (h1 : NoDraw O.nonce) (h2 : ∀ s t, NoDraw (O.salt s t)) (h3 : ∀ s σ w, NoDraw (O.coins s σ w))
    (h4 : ∀ σ a δ, NoDraw (O.T.grow σ a δ)) (h5 : ∀ σ i j s, NoDraw (O.leaf σ i j s)) (h6 : ∀ σ f e l, NoDraw (O.hash σ f e l))
    (h7 : ∀ s σ f m, NoDraw (O.C.first s σ f m)) (h8 : ∀ h, NoDraw (O.C.one h)) (h9 : ∀ h α β m, NoDraw (O.C.second h α β m))
    (ha : ∀ k a h l, NoDraw (O.C.rounds k a h l)) (hb : ∀ h, NoDraw (O.C.chi h)) (hc : ∀ h a b, NoDraw (O.C.third h a b))
    (hd : ∀ h i, NoDraw (O.C.last h i)) (he : ∀ σ a δ c, NoDraw (O.T.reveal σ a δ c)) : NoDraw (O.prove x w) := by
  obtain ⟨s, m0, tell⟩ := x
  refine noDraw_bind h1 fun _ => noDraw_bind (h2 ..) fun σ => noDraw_bind (h3 ..) fun _ => ?_
  refine noDraw_bind (h4 ..) fun _ => noDraw_bind (noDraw_allD fun _ => h5 ..) fun _ => ?_
  refine noDraw_bind (noDraw_all fun _ => h6 ..) fun _ => noDraw_bind (noDraw_all fun _ => h6 ..) fun _ => ?_
  refine noDraw_bind (h7 ..) fun _ => noDraw_bind (h8 _) fun _ => noDraw_bind (h9 ..) fun _ => noDraw_bind (ha ..) fun _ => ?_
  refine noDraw_bind (hb _) fun _ => noDraw_bind (hc ..) fun _ => noDraw_bind (noDraw_search O _ _ (hd _) (he _ _ _) _) fun y => ?_
  rcases y with _ | ⟨_, _, _⟩ <;> trivial
attribute [local irreducible] Ops.prove NoDraw all allD
theorem noDraw_prove (x : P.R.St × P.R.Say) (w) : NoDraw ((ops P).prove x w) := by
  have ha : ∀ z : Z P, linked z = false → ((fun _ => true) z).toNat ≤ 1 := fun _ _ => le_rfl
  have g (σ i a δ) : ∀ n, NoDraw (growTree (node P σ i) a δ n) := fun n => by
    induction n with
    | zero => exact noDraw_pure _
    | succ n ih => exact noDraw_bind ih fun _ => (cost_split ha ..).1
  have r (σ i a δ) : ∀ n j, NoDraw (revealTree (node P σ i) a δ n j) := fun n => by
    induction n with
    | zero => exact fun _ => noDraw_pure _
    | succ n ih => exact fun _ => noDraw_bind (ih _) fun _ => noDraw_bind (cost_node ha ..).1 fun _ => noDraw_pure _
  refine noDraw_prove_of (ops P) x w ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact noDraw_pure _
  · exact fun _ _ => noDraw_call _
  · exact fun _ _ _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_all fun _ => noDraw_call _) fun _ =>
      noDraw_bind (noDraw_all fun _ => noDraw_call _) fun _ => noDraw_pure _
  · exact fun σ _ _ => noDraw_allD fun i => g σ i _ _ _
  · exact fun σ i j s => (cost_leaf ha σ i j s).1
  · exact fun σ f e l => (cost_label ha σ f e l).1
  · exact fun s σ f m => (cost_first ha s σ f m).1
  · exact fun h => (cost_one ha h).1
  · exact fun _ _ _ _ => noDraw_call _
  · exact noDraw_rounds (chain P) (fun _ _ => noDraw_pure _) fun _ _ _ => noDraw_pure _
  · exact fun h => (cost_chi ha h).1
  · exact fun _ _ _ => noDraw_call _
  · exact fun h i => (cost_last ha h i).1
  · exact fun σ _ _ _ => noDraw_map _ (noDraw_allD fun i => r σ i _ _ _ _)
end Vrf.Vole.Cipher
