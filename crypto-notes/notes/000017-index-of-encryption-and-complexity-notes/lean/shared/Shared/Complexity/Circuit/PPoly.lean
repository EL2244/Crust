import Shared.Complexity.Circuit.Verifier
import Shared.Complexity.Circuit.Bridge
import Shared.Complexity.Definitions.CircuitClasses

/-!
# Advice and circuits

P/poly is the class of languages with circuits of polynomial size, and NP/poly is that of languages with nondeterministic
circuits of polynomial size.
-/

noncomputable section

namespace Complexity

variable {L : Lang}

/-- A language is in `C/poly` if and only if it is in `C` relative to a short code `e n` of each length `n`. -/
theorem mem_withAdvice_iff_tuples {C : Set Lang} [Robust C] : L ∈ withAdvice C ↔ ∃ e : ℕ → Tree, (PTime e fun n => n) ∧
    (PBound enc fun n => (e n).size) ∧ PIn (ext e fun n => Fin n → Bool) (fun p => List.ofFn p.2 ∈ L) C := by
  constructor
  · rintro ⟨V, hV, adv, c, short, spec⟩
    obtain ⟨e, known, small⟩ : ∃ e : ℕ → Tree, (PTime e fun n => (n, adv n)) ∧ PBound enc fun n => (e n).size :=
      ⟨fun n => enc (n, adv n), PTree.self, PSize.pair (f := fun n => n) (g := adv) PTime.self.size
        ((Bounded.const Bool).psize_list ((PTime.self.poly c).pbound.of_le short))⟩
    have len : PTime e fun n => n := known.fst
    have advice : PTime e adv := known.snd
    have input : PTime (ext e fun n => Fin n → Bool) fun p => List.ofFn p.2 := by ptime
    exact ⟨e, len, small, (PIn.of_mem hV (input.pair advice.weaken).encode).congr
      fun p => by rw [spec, List.length_ofFn]⟩
  · rintro ⟨e, -, small, h⟩
    let code (x : List Bool) : Tree := enc (x, (e x.length).word)
    have known : PTime code fun x => (x, (e x.length).word) := PTree.self
    have input : PTime code fun x => x := known.fst
    have tuple : PTime code fun x (i : Fin x.length) => x.getD i false :=
      .lam (.fin input.length) (.getD input.weaken (.finVal .var) (.const false))
    obtain ⟨V, hV, spec⟩ := (h.pull (e' := code) (fun x => ⟨x.length, fun i => x.getD i false⟩)
      ((PTree.of_word known.snd).node tuple)).exists_lang
    obtain ⟨c, -, hc⟩ := small.exists_le_poly (t := fun n => n) 0
    refine ⟨V, hV, fun n => (e n).word, c, fun n => (Tree.length_word _).trans_le (hc n), fun x => Iff.trans ?_ (spec x)⟩
    simp

/-- The bound on the size may be asked for at every length. -/
theorem mem_PPoly_iff : L ∈ PPoly ↔ ∃ c, ∀ n, HasCirc (atLength L n) (poly c n) := by
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨N, large⟩ := Filter.eventually_atTop.1 h
    choose s hs using fun n => (⟨_, .table (atLength L n)⟩ : ∃ s, HasCirc (atLength L n) s)
    obtain ⟨d, -, hd⟩ := ((PTime.self.powConst c).pbound.add (.const (∑ n ∈ Finset.range N, s n))).exists_le_poly
      (t := fun n => n) 0
    refine ⟨d, fun n => HasCirc.mono ?_ (hd n)⟩
    rcases le_or_gt N n with le | lt
    · exact (large n le).hasCirc.mono (Nat.le_add_right ..)
    · exact (hs n).mono ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 lt)).trans (Nat.le_add_left ..))
  · rintro ⟨c, h⟩
    refine ⟨c + 1, Filter.eventually_atTop.2 ⟨2, fun n hn => ((h n).mono ?_).inSize⟩⟩
    have : c ≤ n ^ c := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hn c)
    have := Nat.mul_le_mul_left (n ^ c) hn
    simp only [poly, Nat.pow_succ]
    omega

/-- **P/poly is the class of languages with circuits of polynomial size.** -/
theorem PPoly_eq_withAdvice : PPoly = withAdvice P := by
  classical
  ext L
  rw [mem_PPoly_iff, mem_withAdvice_iff_tuples]
  constructor
  · rintro ⟨c, h⟩
    obtain ⟨e, len, small, value⟩ := exists_advice (e := enc) (Y := fun _ => Bool) h (PTime.self.poly c).pbound
      (.arrow (.fin .self) (.const Bool)) (.const Bool)
    exact ⟨e, len, small, pIn_P.2 value⟩
  · rintro ⟨e, len, small, h⟩
    obtain ⟨s, hs, circ⟩ := PDec.hasCirc (p := fun n (x : Fin n → Bool) => List.ofFn x ∈ L) (pIn_P.1 h)
      (.arrow (.fin len) (.const Bool))
    obtain ⟨c, -, hc⟩ := (hs.pull_of_size (fun n => n) small).exists_le_poly (t := fun n => n) 0
    exact ⟨c, fun n => (circ n).mono (hc n)⟩

theorem P_subset_PPoly : P ⊆ PPoly := fun _ h => PPoly_eq_withAdvice ▸
  mem_withAdvice_iff_tuples.2 ⟨enc, .self, .size, .of_mem h (by ptime)⟩

/-- **NP/poly is the class of languages with nondeterministic circuits of polynomial size.** -/
theorem mem_withAdvice_NP_iff : L ∈ withAdvice NP ↔ ∃ c, ∀ n, ∃ w ≤ poly c n,
    ∃ V : (Fin n → Bool) × (Fin w → Bool) → Bool, HasCirc V (poly c n) ∧ ∀ x, List.ofFn x ∈ L ↔ ∃ y, V (x, y) = true := by
  classical
  rw [mem_withAdvice_iff_tuples]
  constructor
  · rintro ⟨e, len, small, h⟩
    obtain ⟨k, q, hk, hq, spec⟩ := PIn.tuple_verifier (C := P) h
    -- the length of the witness is at most `w n`, whatever the input
    obtain ⟨b, hb, le⟩ := hk.pbound.exists_forall_le (.pi (.fin len) (.const Bool))
    obtain ⟨w, hw, le'⟩ := hb.exists_ptime
    let X (n : ℕ) := (Fin n → Bool) × (Fin (w n) → Bool)
    have input : PTree (ext e X) fun p => ext e (fun n => Fin n → Bool) ⟨p.1, p.2.1⟩ := ptree_ext.node PTime.var.fst
    have witness : PTime (ext e X) fun p => List.ofFn p.2.2 := by unfold X; ptime
    have test : PDec (ext e X) fun p => q ⟨p.1, p.2.1⟩ fun i => (List.ofFn p.2.2).getD i false :=
      (pIn_P.1 hq).pull (fun p : Σ n, X n => ⟨⟨p.1, p.2.1⟩, fun i => (List.ofFn p.2.2).getD i false⟩)
        (input.node (PTime.lam (f := fun (p : Σ n, X n) (i : Fin (k ⟨p.1, p.2.1⟩)) => (List.ofFn p.2.2).getD i false)
          (.fin (hk.pull _ input)) (.getD witness.weaken (.finVal .var) (.const false))))
    obtain ⟨s, hs, circ⟩ := PDec.hasCirc (p := fun n (z : X n) => q ⟨n, z.1⟩ fun i => (List.ofFn z.2).getD i false) test
      ((PSpace.arrow (.fin len) (.const Bool)).prod (.arrow (.fin hw) (.const Bool)))
    obtain ⟨c, -, hc⟩ := ((hs.add hw.pbound).pull_of_size (fun n => n) small).exists_le_poly (t := fun n => n) 0
    refine ⟨c, fun n => ⟨w n, (Nat.le_add_left ..).trans (hc n), _, (circ n).mono ((Nat.le_add_right ..).trans (hc n)),
      fun x => (spec ⟨n, x⟩).trans ⟨fun ⟨y, hy⟩ => ⟨fun i => (List.ofFn y).getD i false, decide_eq_true ?_⟩,
        fun ⟨y, hy⟩ => ⟨_, of_decide_eq_true hy⟩⟩⟩⟩
    refine (congrArg (q ⟨n, x⟩) (funext fun i => ?_)).mp hy
    have : i.val < w n := i.2.trans_le ((le ⟨n, x⟩).trans (le' n))
    simp [this]
  · rintro ⟨c, h⟩
    choose w hw V circ spec using h
    obtain ⟨e₀, known, small₀⟩ : ∃ e : ℕ → Tree, (PTime e fun n => (n, w n)) ∧ PBound enc fun n => (e n).size :=
      ⟨fun n => enc (n, w n), PTree.self, PSize.pair (f := fun n => n) (g := w) PTime.self.size
        ((PTime.self.poly c).pbound.of_le hw).size_enc_nat⟩
    have len : PTime e₀ fun n => n := known.fst
    have width : PTime e₀ w := known.snd
    obtain ⟨e, old, small, value⟩ := exists_advice (e := e₀) (Y := fun _ => Bool) circ (len.poly c).pbound
      ((PSpace.arrow (.fin len) (.const Bool)).prod (.arrow (.fin width) (.const Bool))) (.const Bool)
    have width : PTime e w := width.pull (fun n => n) old
    refine ⟨e, len.pull (fun n => n) old, small.pull_of_size (fun n => n) small₀, ?_⟩
    exact (PIn.exists_bounded (C := P) (β := fun p : Σ n, Fin n → Bool => Fin (w p.1) → Bool)
      (q := fun p y => V p.1 (p.2, y) = true) (PDec.pIn (by ptime))).congr fun p => spec p.1 p.2

variable {α : Type} {e : α → Tree} {X : α → Type} [∀ a, Bits (X a)] [∀ a, Coded (X a)] [∀ a, Coded (Idx (X a))]

/-- Whatever can be computed from its polynomially many bits has a short code. -/
theorem PSpace.toBounded (h : PSpace e X) : Bounded e X :=
  .of_psize (PBound.pull_of_size (PTime.size h.write) (fun p => p) (((PBound.size (e := fun p : Σ a, X a => e p.1)).add
    (((Bounded.pi (δ := fun _ _ => F2) h.idx (.const F2)).pull (e' := fun p : Σ a, X a => e p.1) Sigma.fst .self).psize
      fun p => bits p.2)).add (.const 1)))

/-- A test that reduces to a language of P/poly has circuits of polynomial size. -/
theorem PIn.hasCirc {p : ∀ a, X a → Prop} [∀ a x, Decidable (p a x)] (h : PIn (ext e X) (fun q => p q.1 q.2) PPoly)
    (hX : PSpace e X := by ptime) : ∃ s, PBound e s ∧ ∀ a, HasCirc (fun x => decide (p a x)) (s a) := by
  obtain ⟨L, ⟨V, hV, adv, c, short, spec⟩, f, hf, eq⟩ := PPoly_eq_withAdvice ▸ h
  obtain ⟨b₀, hb₀, le₀⟩ := hf.length.pbound.exists_forall_le hX.toBounded
  obtain ⟨b, hb, le⟩ := hb₀.exists_ptime
  -- the circuit holds the advice for every length that can occur
  let table (a : α) := (List.range (b a + 1)).map adv
  have small : PSize e table := .list (hb.succ.pbound.of_le fun a => by simp [table]) <|
    (Bounded.const Bool).psize_list <| ((hb.poly c).pbound.pull Sigma.fst .self).of_le fun ⟨a, l, hl⟩ => by
      obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hl
      exact (short n).trans (Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_of_lt_succ (List.mem_range.1 hn)) c) c)
  let e' (a : α) : Tree := .node (e a) (enc (table a))
  have old : PTree e' e := PTree.self.fst
  have advice : PTime e' table := PTree.self.snd
  have query : PTime (ext e' X) f := hf.pull (fun q => q) (old.ext_map (φ := fun a => a) X)
  have test : PDec (ext e' X) fun q => p q.1 q.2 :=
    (pIn_P.1 (PIn.of_mem hV (query.pair (.getD advice.weaken query.length (.const []))).encode)).congr fun q => by
      have : (f q).length < b q.1 + 1 := Nat.lt_succ_of_le ((le₀ q).trans (le _))
      exact (eq q).trans ((spec _).trans (by simp [table, this]))
  obtain ⟨s, hs, circ⟩ := test.hasCirc (hX.pull (fun a => a) old)
  exact ⟨s, hs.pull_of_size (fun a => a) ((PBound.size.add small).add (.const 1)), circ⟩

end Complexity
