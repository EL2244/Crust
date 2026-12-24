import OneWayHelp.Machines.Oracles
import OneWayHelp.Statements

/-!
# The forms of the conjecture that fall

Corollary 7.6. Part (a) of the main theorem gives a reduction of each of the three types with the one-way function, and
parts (b) and (c) say that there is none without it.
-/

noncomputable section
namespace OneWayHelp
open Complexity Cryptography

/-- Queries and answers can be translated in polynomial time. -/
theorem BlackBox.translate {Ω Ω₁ Ω₂ : Type} [Oracle Ω] [Oracle Ω₁] [Oracle Ω₂] {F : Ω → Ω₁} (h : BlackBox F)
    {G : Ω → Ω₂} (f : Query Ω₂ → Query Ω₁) (g : Answer Ω₁ → Answer Ω₂) (hf : PTime enc f) (hg : PTime enc g)
    (eq : ∀ O q, ask (G O) q = g (ask (F O) (f q))) : BlackBox G := by
  obtain ⟨M, hM, run⟩ := h
  let M' : OracleAlgorithm (Query Ω₂) (Query Ω) (Answer Ω) (Answer Ω₂) :=
    ⟨fun x => M.rounds (f x), fun x => M.query (f x), fun x l => g (M.output (f x) l)⟩
  have same (O : Ω) (x : Query Ω₂) (k : ℕ) : M'.answers (ask O) x k = M.answers (ask O) (f x) k := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [OracleAlgorithm.answers, ih]; rfl
  have input : PTime (enc : Query Ω₂ × List (Answer Ω) → Tree) fun p => (f p.1, p.2) :=
    (hf.polyTime.call PTime.self.fst).pair PTime.self.snd
  obtain ⟨c, short⟩ := hM.short
  obtain ⟨c', le⟩ := (hf.size.add (.const 1)).pow c
  refine ⟨M', ⟨(hM.rounds.call hf).polyTime, (hM.query.call input).polyTime,
    (hg.polyTime.call (hM.output.call input)).polyTime, c', fun x l lt => (short (f x) l lt).trans ?_⟩,
    fun O => funext fun x => ?_⟩
  · simpa only [codeLength_eq] using le x
  · rw [eq, ← run]
    exact congrArg (fun l => g (M.output (f x) l)) (same O x _)

variable {P Q : Primitive}

/-- For each fixed `d`, a machine can write down `nᵈ` itself. -/
theorem HasSingleBlackBoxProof.hasBlackBoxProof {C : Q.Candidate → P.Candidate} (h : HasSingleBlackBoxProof P Q C) :
    HasBlackBoxProof P Q C := by
  obtain ⟨S, ⟨coins, F, hcoins, hF, eq⟩, works⟩ := h
  intro d
  have power : PTime (enc : ℕ → Tree) fun n => (n, n ^ d) := PTime.self.pair (PTime.self.powConst d)
  have few : PolyTime fun n : ℕ => coins (n, n ^ d) := (hcoins.call power).polyTime
  refine ⟨fun O n => S O (n, n ^ d), ⟨_, fun O n => F O (n, n ^ d), few, ?_, fun _ _ => eq ..⟩, works d⟩
  let Long := Σ p : ℕ × ℕ, Σ _ : Str (coins p), Answer (Q.Adversary p.1)
  have resize : PTime (enc : Long → Tree) fun a (i : Fin (coins (a.1.1, a.1.1 ^ d))) =>
      if h : i.val < coins a.1 then a.2.1 ⟨i.val, h⟩ else 0 := by
    have h₁ : PTime (enc : Long → Tree) fun a => coins a.1 := hcoins.call PTime.self.sigmaFst
    have h₂ : PTime (enc : Long → Tree) fun a => coins (a.1.1, a.1.1 ^ d) := few.call PTime.self.sigmaFst.fst
    ptime
  refine hF.translate (fun q : Σ n, Σ _ : Str (coins (n, n ^ d)), Query (Q.Adversary n) => ⟨(q.1, q.1 ^ d), q.2⟩)
    (fun a : Long => ⟨a.1.1, fun i => if h : i.val < coins a.1 then a.2.1 ⟨i.val, h⟩ else 0, a.2.2⟩)
    (PTree.node (power.pull Sigma.fst PTree.self.fst) PTree.self.snd)
    (PTree.self.fst.fst.node (PTree.node resize PTree.self.snd.snd)) fun O ⟨n, r, q⟩ => ?_
  exact congrArg (fun r' : Str (coins (n, n ^ d)) =>
    (⟨n, r', ask (F O (n, n ^ d) r) q⟩ : Σ n, Σ _ : Str (coins (n, n ^ d)), Answer (Q.Adversary n)))
    (funext fun i => (dite_eq_left (t := fun h => r ⟨i.val, h⟩) i.2).symm)

theorem SemiBlackBox.forallExists (h : SemiBlackBox P Q) : ForallExistsSemiBlackBox P Q :=
  let ⟨C, ⟨efficient, implements⟩, secure⟩ := h
  fun x hx => ⟨C, efficient, implements x hx, secure x hx⟩

/-- Whatever gives key agreement together with the helper is not useless. -/
theorem not_useless_of_helps (b : NoFullyBlackBoxReduction) (c : NoSemiBlackBoxReduction) {ε : ℕ → ℝ}
    (range : AgreementInRange ε) {𝒵 : Set Primitive} (mem : helper ∈ 𝒵)
    (fully : ParameterAwareFullyBlackBox (KA ε .ordinary) (Q.joint helper))
    (semi : SemiBlackBox (KA ε .ordinary) (Q.joint helper)) :
    ∀ X ∈ [ParameterAwareFullyBlackBox, SemiBlackBox, ForallExistsSemiBlackBox],
      ∀ Y ∈ [ParameterAwareFullyBlackBox, SemiBlackBox, ForallExistsSemiBlackBox],
        ¬Useless X Y Q (KA ε .ordinary) 𝒵 := by
  intro X hX Y hY useless
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hX hY
  have alone := useless helper mem (by rcases hX with rfl | rfl | rfl; exacts [fully, semi, semi.forallExists])
  rcases hY with rfl | rfl | rfl
  exacts [(b _).2 ε range alone, c.2 ε range alone.forallExists, c.2 ε range alone]

/-- **Corollary 7.6,** from the three parts of Theorem 5.1. -/
theorem notUseless_of (a : TogetherTheyGiveKeyAgreement) (b : NoFullyBlackBoxReduction)
    (c : NoSemiBlackBoxReduction) : OneWayFunctionsAreNotUseless := by
  intro ε range 𝒵 mem
  obtain ⟨C, -, a⟩ := a
  have fully (s) : ParameterAwareFullyBlackBox (KA ε s) ((OWF s).joint helper) :=
    ⟨C, (a ε s range).1, (a ε s range).2.1.hasBlackBoxProof⟩
  have semi : SemiBlackBox (KA ε .ordinary) ((OWF .ordinary).joint helper) := ⟨C, (a ε _ range).1, (a ε _ range).2.2⟩
  exact ⟨not_useless_of_helps b c range mem (fully _) semi,
    fun useless => (b _).2 ε range (useless helper mem (fully _))⟩

end OneWayHelp
