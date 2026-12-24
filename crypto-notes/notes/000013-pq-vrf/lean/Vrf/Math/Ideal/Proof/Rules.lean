import Vrf.Math.Ideal.Proof.Cipher
/-! # Rules for ideal ciphers and permutations: the mass of a new answer and the union rule -/
noncomputable section
namespace Vrf.Ideal
open Common Classical Function
open scoped ENNReal
variable {K B Q α σ : Type} {R : Q → Type} [Fintype B]

/-- The number of entries under the key `k`. -/
def keyed (k : K) (T : Entries K B) : ℕ := (T.filter (·.1 = k)).length
omit [Fintype B] in
theorem keyed_le (k : K) (T : Entries K B) : keyed k T ≤ T.length := List.length_filter_le _ _

theorem card_free (k : K) (T : Entries K B) (f : K × B × B → B) {S : Finset B}
    (h : ∀ b, (∀ e ∈ T, e.1 = k → f e ≠ b) → b ∈ S) : Fintype.card B - keyed k T ≤ S.card := by
  have : Sᶜ ⊆ ((T.filter (·.1 = k)).map f).toFinset := fun b hb => by
    by_contra c
    refine Finset.mem_compl.1 hb (h b fun e he hk hf => c ?_)
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, by simpa using hk⟩, hf⟩)
  have h1 := (Finset.card_le_card this).trans (List.toFinset_card_le _)
  rw [List.length_map, Finset.card_compl] at h1
  unfold keyed; omega
/-- A new call has at least `|B|` less the entries under its key as allowed answers. -/
theorem card_allowed {T : Entries K B} {z} (h : New T z) : Fintype.card B - keyed z.1 T ≤ (allowed T z).card := by
  rcases z with ⟨k, x | y⟩
  · exact card_free k T (·.2.2) fun b hb => (allowed_new_inl h).2 fun x' hx => hb _ hx rfl rfl
  · exact card_free k T (·.2.1) fun b hb => (allowed_new_inr h).2 fun y' hy => hb _ hy rfl rfl

/-- At most `m` of the allowed answers meet `E`. -/
def Few (m : ℕ) (T : Entries K B) (z : K × (B ⊕ B)) (E : B → Prop) : Prop :=
  ∃ X : Finset B, X.card ≤ m ∧ ∀ b ∈ allowed T z, E b → b ∈ X

variable [Fintype K] [Nonempty B]
/-- The chance that a new answer is one of at most `m` blocks. -/
theorem new_event_le {T : Entries K B} (hT : Valid T) {z} (h : New T z) (E : B → Prop) {m d : ℕ}
    (hm : Few m T z E) (hd : keyed z.1 T ≤ d) :
    mean (unifOn (allowed T z)) (fun b => ind (E b)) ≤ (m : ℝ≥0∞) / (Fintype.card B - d : ℕ) :=
  hm.elim fun _ hX => mean_unifOn_ind_le (hT.allowed_nonempty z) E hX.2 hX.1 ((Nat.sub_le_sub_left hd _).trans (card_allowed h))
/-- Each new answer has mass at most one over `|B|` less the entries under its key. -/
theorem new_mass_le {T : Entries K B} (hT : Valid T) {z} (h : New T z) (b : B) :
    unifOn (allowed T z) b ≤ ((Fintype.card B - keyed z.1 T : ℕ) : ℝ≥0∞)⁻¹ := by
  rw [← mean_ind_eq, ← one_div, ← Nat.cast_one]
  exact new_event_le hT h _ ⟨{b}, by simp, fun _ _ e => Finset.mem_singleton.2 e⟩ le_rfl
/-- A listed call gets its listed answer. -/
theorem listed_answer {T : Entries K B} (hT : Valid T) {z b} (h : entry z b ∈ T) : unifOn (allowed T z) = .pure b := by
  rw [hT.allowed_eq h, unifOn_singleton]
/-- One call: a repeated entry does no harm, and a new call has at most `m` bad answers. -/
theorem step_bad_le {T : Entries K B} (hT : Valid T) (z) (Good : Entries K B → Prop) {m d : ℕ} (hd : keyed z.1 T ≤ d)
    (rep : ∀ e ∈ T, Good (e :: T)) (new : New T z → Few m T z fun b => ¬ Good (entry z b :: T)) :
    mean (unifOn (allowed T z)) (fun b => ind (¬ Good (entry z b :: T))) ≤ (m : ℝ≥0∞) / (Fintype.card B - d : ℕ) := by
  by_cases h : New T z
  · exact new_event_le hT h _ (new h) hd
  · obtain ⟨b, hb⟩ := not_forall.1 h
    rw [listed_answer hT (not_not.1 hb), mean_pure, ind_neg (not_not.2 (rep _ (not_not.1 hb)))]
    exact zero_le

/-- The union rule for a cipher, many keys. The host `h` of the other calls sees the entries. While marked calls are left
no key has more than `d` entries, and each new call has at most `m` bad answers given the history. -/
theorem cipher_union_keys (h : (x : Q) → σ → Entries K B → PMF (R x × σ)) {o : K × (B ⊕ B) ⊕ Q → Bool}
    (ho : ∀ z, o (.inl z)) (Good : σ → Entries K B → Prop) (Inv : ℕ → σ → Entries K B → Prop) (m d : ℕ)
    (invl : ∀ z n s T b, Inv (n + 1) s T → Inv n s (entry z b :: T))
    (invr : ∀ x n s T, (o (.inr x)).toNat ≤ n → Valid T → Inv n s T → ∀ r ∈ (h x s T).support,
      Inv (n - (o (.inr x)).toNat) r.2 T ∧ (Good s T → Good r.2 T))
    (hd : ∀ k n s T, Inv (n + 1) s T → keyed k T ≤ d)
    (rep : ∀ s T, Good s T → ∀ e ∈ T, Good s (e :: T))
    (new : ∀ z n s T, Valid T → Inv (n + 1) s T → Good s T → New T z →
      Few m T z fun b => ¬ Good s (entry z b :: T))
    {p : Prog (K × (B ⊕ B) ⊕ Q) (Two (fun _ => B) R) α} {q : ℕ} (hp : p.Calls o q) {s T} (hT : Valid T) (hi : Inv q s T)
    (hg : Good s T) : mean (lawWith (Lazy.beside lazyCipher h) p (s, T)) (fun r => ind (¬ Good r.2.1 r.2.2))
      ≤ q * ((m : ℝ≥0∞) / (Fintype.card B - d : ℕ)) :=
  (Lazy.cipher K B).union h ho Good Inv _ (fun z n s T _ i b _ => invl z n s T b i) invr
    (fun z n s T v i g => step_bad_le v z (Good s) (hd _ n s T i) (rep s T g) (new z n s T v i g)) hp hT hi hg

/-- The union rule from empty tables, for the cipher drawn whole. The weight `w` of the host's state grows by at most one
at a marked call, so a history has fewer than `q` items. -/
theorem cipher_union (h : (x : Q) → σ → Entries K B → PMF (R x × σ)) {o : K × (B ⊕ B) ⊕ Q → Bool}
    (ho : ∀ z, o (.inl z)) (Good : σ → Entries K B → Prop) (w : σ → ℕ) (m q : ℕ)
    (other : ∀ x s T, Valid T → ∀ r ∈ (h x s T).support, w r.2 ≤ w s + (o (.inr x)).toNat ∧ (Good s T → Good r.2 T))
    (rep : ∀ s T, Good s T → ∀ e ∈ T, Good s (e :: T))
    (new : ∀ z s T, Valid T → w s + T.length < q → Good s T → New T z →
      Few m T z fun b => ¬ Good s (entry z b :: T))
    {p : Prog (K × (B ⊕ B) ⊕ Q) (Two (fun _ => B) R) α} (hp : p.Calls o q) {s} (hs : w s = 0) (hg : Good s []) :
    mean (World.cipher K B).μ (fun E => mean (lawWith (Lazy.beside (readCipher E) h) p (s, []))
      fun r => ind (¬ Good r.2.1 r.2.2)) ≤ q * ((m : ℝ≥0∞) / (Fintype.card B - q : ℕ)) := by
  have j := (Lazy.cipher K B).joint_beside h p s valid_nil fun r _ => ind (¬ Good r.2.1 r.2.2)
  simp only [mean_const, cipher_lazy, cipher_read, cipher_post_nil] at j
  refine j.le.trans (cipher_union_keys h ho Good (fun n s T => w s + T.length + n ≤ q) m q
    (fun z n s T b i => by simp only [List.length_cons]; omega)
    (fun x n s T l v i r hr => ⟨by have := (other x s T v r hr).1; omega, (other x s T v r hr).2⟩)
    (fun k n s T i => (keyed_le k T).trans (by omega)) rep (fun z n s T v i => new z s T v (by omega)) hp valid_nil
    (by simp [hs]) hg)

/-! ## A permutation is a cipher with one key -/
variable (B)
/-- The ideal permutation, drawn as it is read. -/
@[reducible] def Lazy.perm : Lazy (World.perm B) where
  τ := Entries Unit B
  start := .pure []
  upd z b T := entry ((), z) b :: T
  ans z T := unifOn (allowed T ((), z))
  post T := (posterior T).map (· ())
  Ok := Valid
  ok_start := (Lazy.cipher Unit B).ok_start
  post_start := by
    rw [PMF.pure_bind, cipher_post_nil]; exact @unif_map_equiv _ _ (_) ⟨fun _ => 1⟩ (_) ⟨1⟩ (Equiv.funUnique Unit _)
  ok_upd z := (Lazy.cipher Unit B).ok_upd ((), z)
  step z T h φ := by
    simp only [mean_map]
    exact (Lazy.cipher Unit B).step ((), z) T h fun b E => φ b (E ())
theorem perm_post_nil : (Lazy.perm B).post [] = (World.perm B).μ :=
  (PMF.pure_bind [] (Lazy.perm B).post).symm.trans (Lazy.perm B).post_start
variable {B}
/-- The host that draws each answer of a permutation uniformly among those allowed. -/
def lazyPerm (z : B ⊕ B) (T : Entries Unit B) : PMF (B × Entries Unit B) := lazyCipher ((), z) T
/-- The host that reads a whole permutation and lists the entries that were read. -/
def readPerm (P : Equiv.Perm B) (z : B ⊕ B) (T : Entries Unit B) : PMF (B × Entries Unit B) :=
  readCipher (fun _ => P) ((), z) T
theorem perm_lazy : (Lazy.perm B).lazy = lazyPerm := rfl
theorem perm_read : (Lazy.perm B).read = readPerm := rfl
theorem lazyPerm_holds (p : Prog (B ⊕ B) (fun _ => B) α) :
    ((World.perm B).μ.bind fun P => lawWith (readPerm P) p []) = lawWith lazyPerm p [] := ext_mean fun g => by
  rw [mean_bind, ← perm_post_nil]
  simpa only [mean_const, perm_lazy, perm_read] using (Lazy.perm B).joint p valid_nil fun r _ => g r

/-- The union rule for a permutation drawn whole. -/
theorem perm_union (h : (x : Q) → σ → Entries Unit B → PMF (R x × σ)) {o : (B ⊕ B) ⊕ Q → Bool}
    (ho : ∀ z, o (.inl z)) (Good : σ → Entries Unit B → Prop) (w : σ → ℕ) (m q : ℕ)
    (other : ∀ x s T, Valid T → ∀ r ∈ (h x s T).support, w r.2 ≤ w s + (o (.inr x)).toNat ∧ (Good s T → Good r.2 T))
    (rep : ∀ s T, Good s T → ∀ e ∈ T, Good s (e :: T))
    (new : ∀ z s T, Valid T → w s + T.length < q → Good s T → New T ((), z) →
      Few m T ((), z) fun b => ¬ Good s (entry ((), z) b :: T))
    {p : Prog ((B ⊕ B) ⊕ Q) (Two (fun _ => B) R) α} (hp : p.Calls o q) {s} (hs : w s = 0) (hg : Good s []) :
    mean (World.perm B).μ (fun P => mean (lawWith (Lazy.beside (readPerm P) h) p (s, []))
      fun r => ind (¬ Good r.2.1 r.2.2)) ≤ q * ((m : ℝ≥0∞) / (Fintype.card B - q : ℕ)) := by
  have j := (Lazy.perm B).joint_beside h p s valid_nil fun r _ => ind (¬ Good r.2.1 r.2.2)
  rw [perm_post_nil] at j
  simp only [mean_const] at j
  refine j.le.trans ((Lazy.perm B).union h ho Good (fun n s T => w s + T.length + n ≤ q) _
    (fun z n s T _ i b _ => by simp only [List.length_cons]; omega)
    (fun x n s T l v i r hr => ⟨by have := (other x s T v r hr).1; omega, (other x s T v r hr).2⟩)
    (fun z n s T v i g => step_bad_le v ((), z) (Good s) ((keyed_le _ T).trans (by omega)) (rep s T g)
      (new z s T v (by omega) g)) hp valid_nil (by simp [hs]) hg)
end Vrf.Ideal
