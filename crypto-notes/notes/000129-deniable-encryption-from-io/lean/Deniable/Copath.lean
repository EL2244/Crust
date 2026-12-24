import Shared.Cryptography.Pseudorandom.Tree

/-!
# Co-paths in a pseudorandom tree

A node of a binary tree is a list of bits, and `ggm G k p` is the seed at the node `p` when the root has the seed `k`. The seeds
beside the path to `p` are kept in a table with one entry for each depth. The right co-path has the entries at which the path
goes left, and zeros elsewhere. It determines every seed to the right of the path.
-/

noncomputable section
namespace Deniable
open Complexity Cryptography

variable {K : Type} {G : K → K × K} {N j : ℕ} {p q : List F2} {b : F2}

/-- The node that leaves the path `p` at step `j`. -/
def siblingAt (p : List F2) (j : ℕ) : List F2 := p.take j ++ [p.getD j 0 + 1]

/-- The seeds beside the path `p`, in a tree whose seeds are given by `seed`. -/
def siblings (seed : List F2 → K) (p : List F2) : Fin N → K := fun j => seed (siblingAt p j)

/-- The table that has the entries of `L` to the left of the path `p`, and those of `R` to its right. -/
def merge (p : List F2) (L R : Fin N → K) : Fin N → K := fun j => if p[j.val]? = some 0 then R j else L j

@[simp] theorem merge_merge (L L' R : Fin N → K) : merge p L (merge p L' R) = merge p L R :=
  funext fun _ => ite_congr rfl (fun h => ite_eq_left h) fun _ => rfl

theorem law_merge [Finite K] [Nonempty K] (p : List F2) :
    unif (Fin N → K) = (unif _).bind fun R => law fun L => merge p L R := by
  refine .trans (law_fst_of_bijective (e := fun S : (Fin N → K) × _ => (merge p S.2 S.1, merge p S.1 S.2))
    (Function.Involutive.bijective fun S => ?_)).symm (law_prod _)
  ext j <;> by_cases h : p[j.val]? = some 0 <;> simp [merge, h]

/-- The path `q` branches off from `p` at a step where `p` takes the bit `b`. For `b = 0`, it lies to the right of `p`. -/
def Branches (b : F2) (p q : List F2) : Prop := ∃ u, u ++ [b] <+: p ∧ u ++ [b + 1] <+: q

theorem exists_branches (length : p.length = q.length) (ne : q ≠ p) : ∃ b, Branches b p q := by
  induction p generalizing q with
  | nil => exact absurd (List.length_eq_zero_iff.1 length.symm) ne
  | cons b p ih =>
    obtain ⟨c, q, rfl⟩ := List.exists_cons_of_length_eq_add_one length.symm
    rcases (by decide : ∀ b c : F2, c = b ∨ c = b + 1) b c with rfl | rfl
    · obtain ⟨b, u, h⟩ := ih (q := q) (by simpa using length) (by simpa using ne)
      exact ⟨b, c :: u, by simpa using h⟩
    · exact ⟨b, [], by simp⟩

/-- What is to the right of a path that is to the right of `p` is itself to the right of `p`. -/
theorem Branches.siblingAt (h : Branches 0 p q) (left : q[j]? = some 0) : Branches 0 p (siblingAt q j) := by
  obtain ⟨u, hp, q, rfl⟩ := h
  rcases lt_trichotomy j u.length with lt | rfl | gt
  · rw [List.append_assoc, List.getElem?_append_left lt] at left
    refine ⟨u.take j, .trans ?_ ((List.prefix_append _ _).trans hp), ?_⟩
    · simpa [List.take_add_one, left] using u.take_prefix (j + 1)
    · simp [Deniable.siblingAt, List.take_append_of_le_length lt.le, List.getElem?_append_left lt, left]
  · simp at left
  · exact ⟨u, hp, (List.prefix_take_iff.2 ⟨List.prefix_append _ _, by simpa using gt⟩).trans (List.prefix_append _ _)⟩

/-- The seed at `q`, computed from the entry of the table `S` at which `q` leaves the path `p`. -/
def derive [Zero K] (G : K → K × K) (p : List F2) (S : Fin N → K) (q : List F2) : K :=
  let j := (p.zip q).findIdx fun bits => decide (bits.1 ≠ bits.2)
  ggm G ((List.ofFn S).getD j 0) (q.drop (j + 1))

/-- The seeds beside a path, on one side of it, determine the whole tree on that side. -/
theorem derive_eq [Zero K] {S : Fin N → K} {k : K} (short : p.length ≤ N) (h : Branches b p q)
    (hS : ∀ j : Fin N, p[j.val]? = some b → S j = siblings (ggm G k) p j) : derive G p S q = ggm G k q := by
  obtain ⟨u, ⟨p, rfl⟩, q, rfl⟩ := h
  have first : ((u ++ [b] ++ p).zip (u ++ [b + 1] ++ q)).findIdx (fun bits => decide (bits.1 ≠ bits.2)) = u.length := by
    clear short hS
    induction u with
    | nil => simp [List.findIdx_cons]
    | cons c u ih => simpa [List.findIdx_cons] using ih
  have lt : u.length < N := by simp at short; omega
  simp only [derive, first]
  rw [ggm_append k (u ++ [b + 1]), List.drop_left' (by simp)]
  simp [lt, hS ⟨u.length, lt⟩ (by simp), siblings, siblingAt]

/-- The seed at the end of a path and the seeds beside it are jointly pseudorandom. -/
theorem pseudorandom_siblings [Bits K] [Finite K] [Nonempty K] {S c : ℕ} {ε : ℝ} (length : p.length = N)
    (h : Pseudorandom (law G) (S + (N + 1) * (N * c)) ε) (circ : HasCirc G c) :
    Pseudorandom (law fun k => ((siblings (ggm G k) p : Fin N → K), ggm G k p)) S (((N + 1) * N : ℕ) * ε) := by
  subst length
  let node (a : Option (Fin p.length)) := a.elim p fun j => siblingAt p j
  have differs (a) (j : Fin p.length) (lt : j < (node a).length) : (node a)[j.val] ≠ p[j.val] ↔ a = some j := by
    rcases a with _ | i
    · simp [node]
    · have : j.val < i ∨ j.val = i := by simp [node, siblingAt] at lt; omega
      rcases this with lt | eq
      · simp [node, siblingAt, List.getElem_append_left, lt, Fin.ext_iff, lt.ne']
      · simp [node, siblingAt, Fin.ext eq]
  have free (a a') (h : node a <+: node a') : a = a' := by
    have same (j : Fin p.length) (lt : j < (node a).length) : a = some j ↔ a' = some j := by
      rw [← differs a j lt, ← differs a' j (lt.trans_le h.length_le), h.getElem lt]
    rcases a with _ | j
    · exact Option.ext fun j => same j j.2
    · exact ((same j (by simp [node, siblingAt])).1 rfl).symm
  have all := ggm_prefixFree (S' := S) (l := p.length) h circ (p := node)
    (by rintro (_ | j) <;> simp [node, siblingAt, Nat.succ_le_iff]) free (by simp)
  have split : Function.Bijective fun s : Option (Fin p.length) → K => (fun j => s (some j), s none) :=
    (Equiv.piOptionEquivProd.trans (.prodComm _ _)).bijective
  exact (all.map_proj (by fun_prop) (law_bijective split)).mono le_rfl (by simp [mul_assoc])

end Deniable
