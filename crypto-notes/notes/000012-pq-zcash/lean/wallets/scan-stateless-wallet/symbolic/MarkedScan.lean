import Scan
/-! The scan as a left fold that keeps credited notes with spent marks and no list of nullifiers. It depends on the order of the chain,
and agrees with unspent, on notes of positive value, where no such note is spent before it is held. -/
namespace WalletSymbolic
open Tm
section
variable [Sc]
abbrev Held := List ((Real × Nat) × Bool)
def markStep (A : Acct) (s : Held) (i : Item) : Held :=
  (s.map fun n => (n.1, n.2 || decide (n.1.1.nf A ∈ i.nfs))) ++ (i.outs.filterMap (credit A)).map (·, false)
def marks (A : Acct) (C : List Item) : Held := C.foldl (markStep A) []
def unmarked (s : Held) : List (Real × Nat) := (s.filter (!·.2)).map (·.1)
def worth (l : List (Real × Nat)) : List (Real × Nat) := l.filter (0 < ·.2)
/-- item i shows no nullifier of a note of positive value that item j credits -/
def Apart (A : Acct) (i j : Item) : Prop := ∀ n ∈ j.outs.filterMap (credit A), 0 < n.2 → n.1.nf A ∉ i.nfs
/-- no note of positive value has its nullifier in its own item or an earlier one -/
def Ordered (A : Acct) (C : List Item) : Prop := C.Pairwise (Apart A) ∧ ∀ i ∈ C, Apart A i i
theorem Ordered.sublist {A C C'} (h : Ordered A C) (s : C'.Sublist C) : Ordered A C' :=
  ⟨h.1.sublist s, fun i m => h.2 i (s.subset m)⟩

def later (A : Acct) : List Item → Held
  | [] => []
  | i :: t => (i.outs.filterMap (credit A)).map (fun n => (n, decide (n.1.nf A ∈ nfs t))) ++ later A t
theorem fold_later (A : Acct) : ∀ (C : List Item) (s : Held),
    C.foldl (markStep A) s = s.map (fun n => (n.1, n.2 || decide (n.1.1.nf A ∈ nfs C))) ++ later A C
  | [], s => by simp [later, nfs]
  | i :: t, s => by
    rw [List.foldl_cons, fold_later A t]
    simp [markStep, later, nfs, Function.comp_def, Bool.or_assoc]
theorem later_notes (A : Acct) : ∀ C, (later A C).map (·.1) = notes A C
  | [] => rfl
  | i :: t => by
    have := later_notes A t
    simp [later, notes, outs, Function.comp_def] at this ⊢
    exact this
theorem later_exact {A : Acct} : ∀ {C}, Ordered A C → ∀ x ∈ later A C, 0 < x.1.2 → x.2 = decide (x.1.1.nf A ∈ nfs C)
  | [], _, _, m, _ => nomatch m
  | i :: t, od, x, m, p => by
    have e : nfs (i :: t) = i.nfs ++ nfs t := by simp [nfs]
    rcases List.mem_append.1 m with m | m
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 m
      have := od.2 i (.head _) n hn p
      simp [e, this]
    · have a : x.1 ∈ notes A t := later_notes A t ▸ List.mem_map_of_mem m
      obtain ⟨o, ho, c⟩ := List.mem_filterMap.1 a
      obtain ⟨j, hj, oj⟩ := List.mem_flatMap.1 ho
      have := (List.pairwise_cons.1 od.1).1 j hj _ (List.mem_filterMap.2 ⟨o, oj, c⟩) p
      rw [later_exact (od.sublist (List.sublist_cons_self ..)) x m p]
      simp [e, this]
/-- the fold holds the credited notes, and marks one of positive value exactly if its nullifier is on the chain -/
theorem marks_exact {A : Acct} {C} (h : Ordered A C) :
    (marks A C).map (·.1) = notes A C ∧ ∀ x ∈ marks A C, 0 < x.1.2 → (x.2 = true ↔ x.1.1.nf A ∈ nfs C) := by
  have e : marks A C = later A C := by simp [marks, fold_later]
  rw [e]
  exact ⟨later_notes A C, fun x m p => by simp [later_exact h x m p]⟩
theorem marks_unspent {A : Acct} {C} (h : Ordered A C) : worth (unmarked (marks A C)) = worth (unspent A C) := by
  obtain ⟨a, b⟩ := marks_exact h
  unfold worth unmarked unspent
  rw [← a]
  simp only [List.filter_map, List.filter_filter]
  congr 1
  refine List.filter_congr fun x m => ?_
  by_cases p : 0 < x.1.2
  · have := b x m p
    cases e : x.2 <;> simp_all
  · simp [p]

/-- the value that a witness counts -/
def Wit.val (x : Wit) : Nat := match x.v, x.w with
  | num v, num m ⊗ num a ⊗ _ => if m = 1 then a else v - a
  | _, _ => 0
def rhoOf : Tm → Tm | h _ (_ ⊗ rho ⊗ _) => rho | _ => num 0
/-- The spend rule on the items after P, with the witnesses ws of the chain's proofs: each nullifier has a witness of value 0 or with
a leaf in an earlier item, and a proved output commits to the nullifier beside it. -/
def Rooted (ws : List Wit) : List Item → List Item → Prop
  | _, [] => True
  | P, i :: t => (∀ f ∈ i.nfs, ∃ x ∈ ws, x.nf = f ∧ (x.val = 0 ∨ x.lam ∈ (outs P).map Outp.lam)) ∧
      (∀ o ∈ i.outs, o.mint = false → rhoOf o.cm = o.rho) ∧ Rooted ws (P ++ [i]) t
instance decRooted (ws) : (P C : List Item) → Decidable (Rooted ws P C)
  | _, [] => isTrue trivial
  | P, i :: t => by unfold Rooted; have := decRooted ws (P ++ [i]) t; infer_instance
theorem credit_val {A o n} (e : credit A o = some n) : (witOf A n.1).val = n.2 := by
  obtain ⟨_, _, c, v, d, _, f⟩ := credit_spec e
  simp only [Wit.val, witOf, c, d, Outp.w]
  cases hm : o.mint <;> simp [hm] at f ⊢ <;> omega
theorem lam_slot {A n} {o o' : Outp} (e : credit A o = some n) (r : o'.mint = false → rhoOf o'.cm = o'.rho) (l : o.lam = o'.lam) :
    o'.slot = o.slot := by
  obtain ⟨a, b, _⟩ := credit_spec e
  simp only [Outp.lam, lamOf, Outp.w, Tm.h.injEq, Tm.pair.injEq, Tm.num.injEq] at l
  have m := l.2.2.1
  have p := l.2.2.2.2
  have q : rhoOf o'.cm = o.rho := by rw [← l.2.1, a, b]; rfl
  cases hm : o.mint <;> cases hm' : o'.mint <;> simp [Outp.slot, hm, hm', p] at m ⊢
  rw [← r hm', q]
theorem ordered_from {A : Acct} {ws} : ∀ {C P}, Valid (P ++ C) → (∀ o ∈ outs P, o.mint = false → rhoOf o.cm = o.rho) →
    Rooted ws P C → Ordered A C
  | [], _, _, _, _ => ⟨.nil, fun _ m => nomatch m⟩
  | i :: t, P, v, r, ro => by
    have ih : Ordered A t := ordered_from (P := P ++ [i]) (by simpa using v) (fun o m => by
      simp only [outs, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append] at m
      exact m.elim (r o) (ro.2.1 o)) ro.2.2
    have a : ∀ j ∈ i :: t, Apart A i j := fun j hj n hn p f => by
      obtain ⟨o, oj, c⟩ := List.mem_filterMap.1 hn
      obtain ⟨x, _, e, s⟩ := ro.1 _ f
      have l := (spent_exact c x).1.2 e
      rcases s with s | s
      · rw [wit_unique (l.trans (spendable c).1.symm), credit_val c] at s; omega
      · obtain ⟨o', m, e'⟩ := List.mem_map.1 s
        unfold Valid at v
        simp only [outs, List.flatMap_append] at v
        exact (List.pairwise_append.1 v).2.2 o' m o (List.mem_flatMap.2 ⟨j, hj, oj⟩) (lam_slot c (r o' m) (l.symm.trans e'.symm))
    exact ⟨.cons (fun j m => a j (.tail _ m)) ih.1, fun j m => by
      rcases List.mem_cons.1 m with rfl | m
      · exact a _ (.head _)
      · exact ih.2 j m⟩
/-- a valid chain that obeys the spend rule is ordered for every account -/
theorem ordered_of_rooted (A : Acct) {ws C} (v : Valid C) (h : Rooted ws [] C) : Ordered A C :=
  ordered_from (P := []) v (fun _ m => nomatch m) h
end
attribute [local instance] scMK
namespace ScanExecutable
def r0 : Tm := coin (nm 40) (nm 41) (num 7) [p0 30 (bo.addr (nm 31)), p1]
def ws : List Wit := (n0.map (witOf al)).toList ++ [dumWit al (nonce r0 0) 0, dumWit al (nonce r0 1) 0, dumWit al (nonce r0 1) 1]
/-- the chain with a mint and a payment meets the hypotheses; in reverse it does not, and the fold then counts the spent mint -/
theorem marks_play : Valid ch ∧ Rooted ws [] ch ∧ ((unmarked (marks al ch)).map (·.2)).sum = 48 ∧
    ¬ Rooted ws [] ch.reverse ∧ ((unmarked (marks al ch.reverse)).map (·.2)).sum = 148 ∧ balance al ch.reverse = 48 := by
  decide +kernel
end ScanExecutable
end WalletSymbolic
