import AnyHardCode.Calculus.Counting.Merge
import AnyHardCode.Exponential.Cycle.Generating

/-! # Counting the images of a point (Lemmas 13.3 and 13.5)

A point has fewer than `h²` images. If two symmetries send it to the same place, their quotient fixes it. So from many
symmetries we get either many images, or a new symmetry that fixes the point. -/

noncomputable section
namespace AnyHardCode.Setting
open Complexity Equiv Equiv.Perm Finset

variable {c : ℕ} (S : Setting c)

/-- The point `s` has at least `j` images under symmetries that fix `B` and agree with `g` on `D`, or else `Ψ` is true. -/
@[efficient] abbrev images (j : ℕ) (g : Perm S.W) (D : Finset S.W) (s : S.P) (B : Finset S.P) (Ψ : Line F2) : Line F2 :=
  S.holes.atLeast j (fun t => S.claim g D (insert (s, t) B.diag)) Ψ

section
variable {g g' g'' : Perm S.W} {D D' D'' : Finset S.W} {s : S.P} {B : Finset S.P} {Ψ : Line F2} {Ψ' : S.P → Line F2}

/-- One symmetry gives one image. -/
@[efficient] def oneImage (s : S.P) (Ψ : Line F2) : S.claim g D B.diag ⊢ S.images 1 g D s B Ψ :=
  S.extend s ≫ S.holes.one _ Ψ

/-- No point has `h²` images. -/
@[efficient] def tooMany {j : ℕ} (many : j = S.h * S.h) : S.images j g D s B Ψ ⊢ Ψ :=
  S.holes.overflow j _ Ψ (many ▸ S.few_points)

/-- A symmetry takes `s` to some `t`, so `s` has as many images as `t` has. -/
@[efficient] def shift {j : ℕ} (names : ∀ w ∈ D'', w ∈ D ∧ g w ∈ D' ∧ g' (g w) = g'' w)
    (back : ∀ t, S.claim g D (insert (s, t) B.diag) ⋏ Ψ' t ⊢ Ψ) :
    S.claim g D B.diag ⋏ (⋀ t, S.images j g' D' t B (Ψ' t)) ⊢ S.images j g'' D'' s B Ψ :=
  derive symmetry & counts => (S.extend s ⟮symmetry⟯).lookUp counts fun t first count =>
    count.inside (fun _ second => S.multiply names (by grind) ⟮first, second⟯) fun other => back t ⟮first, other⟯

end

/-! ## Adding the images of `h` families -/

/-- **Lemma 13.3.** There are `h` families of symmetries. Family `m` takes three names `a, b, d` to names that have a
3-cycle over `B₁` and that the other families fix. If two families share an image of `s`, their quotient pulls this 3-cycle
back. Otherwise the numbers of images add up. -/
@[efficient] def count {E : Fin S.h → Type} [∀ m, Fintype (E m)] [∀ m, Coded (E m)] {j total : ℕ} {s : S.P}
    {B₀ B₁ B₂ : Finset S.P} {D' : Finset S.W} {Ψ : Line F2} (g : ∀ m, E m → Perm S.W) (a b d : ∀ m, E m → S.W)
    (D : Fin S.h → Finset S.W) (sum : 0 < j ∧ j * S.h = total)
    (known : ∀ m e, ∀ w ∈ ({a m e, b m e, d m e} : Finset S.W),
      w ∈ D m ∧ ∀ m' ≠ m, ∀ e', g m e w ∈ D m' ∧ g m' e' (g m e w) = g m e w)
    (fixed : ∀ m e, ∀ w ∈ D', w ∈ D m ∧ g m e w = w) (points : B₁ ⊆ insert s B₀ ∧ B₂ ⊆ B₀)
    (escape : ∀ m e, S.cycle (a m e) (b m e) (d m e) B₁ ⊢ Ψ) :
    (⋀ m, ⋁ e, S.cycle (g m e (a m e)) (g m e (b m e)) (g m e (d m e)) B₁ ⋏ S.images j (g m e) (D m) s B₀ Ψ) ⊢
      S.images total 1 D' s B₂ Ψ :=
  -- Family `m` sends `s` to `t`.
  let sends (m : Fin S.h) (t : S.P) : Line F2 := ⋁ e,
    S.cycle (g m e (a m e)) (g m e (b m e)) (g m e (d m e)) B₁ ⋏ S.claim (g m e) (D m) (insert (s, t) B₀.diag)
  -- So does a symmetry that fixes whatever all the families in `J` fix.
  let summary (J : Finset (Fin S.h)) (t : S.P) : Line F2 :=
    S.claim 1 (univ.filter fun w => ∀ m ∈ J, ∀ e, w ∈ D m ∧ g m e w = w) (insert (s, t) B₀.diag)
  let summarize (J : Finset (Fin S.h)) (m) (inside : m ∈ J) (t) : sends m t ⊢ summary J t :=
    byCases fun e => right ≫ S.widen fun _ hw => (mem_filter.1 hw).2 m inside e
  let clash (J : Finset (Fin S.h)) (m) (outside : m ∉ J) (t) : summary J t ⋏ sends m t ⊢ Ψ :=
    derive other & own => own.cases fun e => assume cycle & symmetry =>
      have quotient : S.claim (g m e) {a m e, b m e, d m e} B₁.diag :=
        S.divide (fun w hw => ⟨(known m e w hw).1, mem_filter.2 ⟨mem_univ _, fun m' inside =>
          (known m e w hw).2 m' (ne_of_mem_of_not_mem inside outside)⟩, rfl⟩) (by grind) ⟮other, symmetry⟯
      escape m e ⟮S.pullBack (by simp) ⟮quotient, cycle⟯⟯
  derive families =>
    have each : ⋀ m, S.holes.atLeast j (sends m) Ψ :=
      families.map fun _ family => family.cases fun e => assume cycle & images =>
        images.inside (fun _ symmetry => .intro e (cycle & symmetry)) id
    have all : S.holes.atLeast total (fun t => ⋁ m, sends m t) Ψ :=
      (S.holes.mergeAll j S.logH sends Ψ summary sum.1 (by simpa using S.h_pos) (by simp [S.h_eq]) summarize clash
        ⟮each⟯).cast (by rw [Fintype.card_fin, sum.2])
    all.inside (fun _ some => some.cases fun m some => some.cases fun e family => S.widen (fixed m e) ⟮family.right⟯) id

/-! ## Doubling the number of images -/

/-- The number `2^k`, as long as it is at most `h²`. -/
@[efficient] def power (k : ℕ) : ℕ := S.h * S.h / 2 ^ (2 * S.logH - k)

theorem power_eq {k : ℕ} (h : k ≤ 2 * S.logH) : S.power k = 2 ^ k := by
  rw [power, h_mul_h, Nat.pow_div (Nat.sub_le ..) two_pos, Nat.sub_sub_self h]

/-- The names of rank above `k`. -/
@[efficient] def above (rank : S.W → ℕ) (k : ℕ) : Finset S.W := univ.filter fun w => k < rank w

@[simp] theorem mem_above {S : Setting c} {rank : S.W → ℕ} {k : ℕ} {w : S.W} : w ∈ S.above rank k ↔ k < rank w := by
  simp [above]

variable {E : Fin (2 * S.logH) → Type} [∀ k, Fintype (E k)] [∀ k, Coded (E k)] (B : Finset S.P) (rank : S.W → ℕ)
  (g : ∀ k, E k → Perm S.W) (Γ Θ : ∀ k, E k → S.P → Line F2)
  (ranked : ∀ k e w, rank (g k e w) = rank w ∧ (k.1 + 1 < rank w → g k e w = w))
  (found : ∀ k e s, Γ k e s ⋏ S.claim (g k e) (S.above rank k) (insert s B).diag ⊢ Θ k e s)
  (back : ∀ k k' : Fin (2 * S.logH), k' < k → ∀ e e' s t,
    S.claim (g k e) univ (insert (s, t) B.diag) ⋏ Θ k' e' t ⊢ Θ k' e' s)

/-- One of the first `k` conclusions of the doubling lemma. -/
@[efficient] abbrev earlier (k : ℕ) (s : S.P) : Line F2 := ⋁ k' : {k' : Fin (2 * S.logH) // k'.1 < k}, ⋁ e, Θ k'.1 e s

/-- After `k` doublings, `s` has `2^k` images, unless we have reached a conclusion. This is the paper's `T_i(s)`. -/
@[efficient] abbrev doubled (k : ℕ) (s : S.P) : Line F2 := S.images (S.power k) 1 (S.above rank k) s B (S.earlier Θ k s)

/-- One doubling. The images of `s` under `g k e` followed by the earlier symmetries are new, or else we can conclude. -/
@[efficient] def double (k : Fin (2 * S.logH)) (s : S.P) (e : E k) :
    (⋀ t, S.doubled B rank Θ k t) ⋏ (S.permutes (g k e) B ⋏ Γ k e s) ⊢ S.doubled B rank Θ (k + 1) s :=
  let Ψ := S.earlier Θ (k + 1) s
  let sends (f : Perm S.W) (k : ℕ) (t : S.P) := S.claim f (S.above rank k) (insert (s, t) B.diag)
  let later : S.earlier Θ k s ⊢ Ψ := scatter (fun k' => ⟨k'.1, Nat.lt_succ_of_lt k'.2⟩) fun k' => .refl (⋁ e, Θ k'.1 e s)
  let pulled (t) : S.claim (g k e) univ (insert (s, t) B.diag) ⋏ S.earlier Θ k t ⊢ Ψ :=
    (usingIn _ fun k' => usingIn _ fun e' => back k k'.1 k'.2 e e' s t) ≫ later
  let clash (t) : Γ k e s ⋏ sends (g k e) k t ⋏ sends 1 k t ⊢ Ψ := derive side & new & old =>
    .intro ⟨k, k.1.lt_succ_self⟩ (.intro e (found k e s ⟮side, S.divide (by simp [ranked]) (by grind) ⟮old, new⟯⟯))
  have lower {w} (h : w ∈ S.above rank (k + 1)) : w ∈ S.above rank k := mem_above.2 (Nat.lt_of_succ_lt (mem_above.1 h))
  derive counts & (symmetry & side) =>
    have new : S.images (S.power k) (g k e) (S.above rank k) s B Ψ := S.shift (by simp [ranked]) pulled ⟮symmetry, counts⟯
    have new := new.inside (fun _ image => side & image) id
    have old := (counts.at s).inside (fun _ => id) fun done => later ⟮done⟯
    (S.holes.merge (Z'' := sends 1 (k + 1)) (S.power k) (S.power k) (by simp [S.power_eq k.2.le])
      (fun _ => right ≫ S.widen fun w hw => ⟨lower hw, (ranked k e w).2 (mem_above.1 hw)⟩)
      (fun _ => S.widen fun _ hw => ⟨lower hw, rfl⟩) clash ⟮new, old⟯).cast
      (by rw [doubled, S.power_eq k.2.le, S.power_eq k.2, Nat.two_pow_succ])

/-- **Lemma 13.5.** Take `2 log h` symmetries, where the `k`-th moves only names of rank at most `k + 1`. Two of their `h²`
products send `s` to the same point. So for some `k`, a symmetry that fixes `s` agrees with the `k`-th on all names of rank
above `k`. -/
@[efficient] def doubling : (⋀ k, ⋀ s, ⋁ e, S.permutes (g k e) B ⋏ Γ k e s) ⊢ ⋀ s, ⋁ x : Σ k, E k, Θ x.1 x.2 s :=
  let premise := ⋀ k, ⋀ s, ⋁ e, S.permutes (g k e) B ⋏ Γ k e s
  let state (k : ℕ) := premise ⋏ ⋀ s, S.doubled B rank Θ k s
  let start : premise ⊢ state 0 := derive symmetries =>
    have identity : S.claim 1 (S.above rank 0) B.diag := S.widen (by simp) ⟮S.trivial _ ⟮.nothing⟯⟯
    symmetries & .all fun s =>
      (S.oneImage s (S.earlier Θ 0 s) ⟮identity⟯).cast (by rw [doubled, S.power_eq (Nat.zero_le _), pow_zero])
  let step (k : Fin (2 * S.logH)) : state k ⊢ state (k + 1) := derive symmetries & counts =>
    symmetries & (symmetries.at k).map fun s some => some.cases fun e symmetry =>
      S.double B rank g Γ Θ ranked found back k s e ⟮counts, symmetry⟯
  start ≫ .iterate state (2 * S.logH) step ≫ derive _ & counts => counts.map fun _ count =>
    (S.tooMany ((S.power_eq le_rfl).trans S.h_mul_h.symm) ⟮count⟯).cases fun k some =>
      some.cases fun e done => .intro ⟨k.1, e⟩ done

end AnyHardCode.Setting
