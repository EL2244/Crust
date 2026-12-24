import Theorems.Fips186.Keys

/-! A.1: each of the five methods succeeds on some input. -/
namespace Standards.Fips186.Example
set_option exponentiation.threshold 1024

/-- A function of 64 bits on seeds. The table makes the first candidate of each search below prime. -/
def rigged : HashFunction :=
  let table : List (ℕ × ℕ) := [
    (0, 9), (2, 13), (4, 41), (17, 74), (30, 804), (56, 44), (74, 3), (76, 3), (78, 47), (83, 46), (91, 235),
    (104, 30), (130, 205), (148, 4), (150, 30), (152, 5), (162, 1), (164, 21), (166, 7), (171, 14), (176, 4),
    (178, 38), (180, 5), (185, 18), (193, 64), (206, 125), (232, 416), (250, 23), (252, 2), (254, 29), (259, 21),
    (264, 1), (266, 32), (268, 20), (273, 120), (278, 5), (280, 5), (282, 2), (287, 8), (295, 56), (308, 35),
    (334, 704), (352, 2), (354, 1), (356, 32), (361, 174), (366, 5), (368, 13), (370, 3), (375, 30), (380, 5),
    (382, 4), (384, 45), (389, 18), (394, 13), (396, 2), (398, 11), (403, 36)]
  { B := 8, L := 8, Hash M _ :=
      let s := natOfBitsMsb M
      let v := (2 * (s + 1000 * (table.lookup s).getD 0) + 3) ^ 9
      ⟨((List.range 64).reverse.map v.testBit).toArray, by simp⟩ }
instance : Takes rigged 16 := ⟨by decide⟩

/-- A test that every number passes, and draws with that test. -/
def lenient : Test := fun _ => some true
def start (k : ℕ) (h : InRange (2048 / 2) (k * 2 ^ 1021) := by decide +kernel) : Starts 2048 :=
  fun _ => ⟨⟨k * 2 ^ 1021, h⟩, fun _ => lenient⟩
def search (d : ℕ) (h : (2 ^ 140 + d) % 2 = 1 ∧ len (2 ^ 140 + d) = 141 := by decide +kernel) : Search 141 :=
  ⟨⟨⟨2 ^ 140 + d, by positivity⟩, h⟩, fun _ => lenient⟩
abbrev Succeeds (x : IfEnds (Option (ℕ × ℕ))) : Prop := (x.bind id).isSome

private theorem trialDivision_eq (c : ℕ) : trialDivision c = (List.range' 2 (c.sqrt - 1)).all (c % · ≠ 0) := by
  rcases lt_or_ge c 2 with h | h
  · interval_cases c <;> simp [trialDivision_zero_one]
  · rw [Bool.eq_iff_iff, trialDivision_iff h, Nat.prime_def_le_sqrt]
    simp only [h, List.all_eq_true, List.mem_range'_1, Nat.dvd_iff_mod_eq_zero, decide_eq_true_eq, true_and, and_imp]
    exact forall₂_congr fun m _ => imp_congr_left (by omega)

/-- B.6, with the first trial division done without a sieve. -/
private def quick (length : ℕ) (seed : BitVec 16) : Option (Prime 16) :=
  if length < 2 then none else
  if ¬length ≥ 33 then
    let x := bitStringToInteger (Hash rigged seed ^^^ Hash rigged (seed + 1))
    let c := 2 * ((2 ^ (length - 1) + x % 2 ^ (length - 1)) / 2) + 1
    if (List.range' 2 (c.sqrt - 1)).all (c % · ≠ 0) then some (⟨c, by omega⟩, seed + 2, 1)
    else ST_Random_Prime.short rigged length seed 0
  else do
    let (c₀, seed, counter) ← quick (ceilDiv length 2 + 1) seed
    let n := iterations rigged length
    ST_Random_Prime.long rigged length c₀ counter
      (ceilDiv (2 ^ (length - 1) + hashSum rigged seed n % 2 ^ (length - 1)) (2 * c₀)) (seed + .ofNat _ n + 1) counter
termination_by length
decreasing_by unfold ceilDiv; omega

private theorem quick_eq : ST_Random_Prime rigged = quick := by
  ext1 length
  induction length using Nat.strong_induction_on with | _ length ih =>
  ext1 seed
  rw [ST_Random_Prime, quick]
  refine if_ctx_congr .rfl (fun _ => rfl) fun _ => if_ctx_congr .rfl (fun _ => ?_) fun _ => ?_
  · dsimp only; split
    next h => rw [ST_Random_Prime.short, trialDivision_eq, if_yes h]
    rfl
  · rw [ih _ (by unfold ceilDiv; omega)]

/-- The four leftmost bits of the prime from B.10, and the next seed. -/
private def top (N₁ N₂ : ℕ) (s : BitVec 16) : Option (ℕ × BitVec 16) :=
  (Provable_Prime_Construction rigged 1024 N₁ N₂ s 65537).map fun r => (r.1 / 2 ^ 1020, r.2.2.2)

private theorem provable_of {N₁ N₂ N₃ N₄ a b : ℕ} {s s' s'' : BitVec 16} (hp : top N₁ N₂ s = some (a, s'))
    (hq : top N₃ N₄ s' = some (b, s'')) (h : b + 1 < a) : Succeeds (provableSteps rigged 2048 65537 8 s N₁ N₂ N₃ N₄) := by
  obtain ⟨⟨p, _, _, _⟩, ep, ⟨⟩⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨⟨q, _, _, _⟩, eq, ⟨⟩⟩ := Option.map_eq_some_iff.1 hq
  have far : ¬close 2048 p q := by simp only [close, decide_eq_true_eq] at h ⊢; omega
  rw [provableSteps, if_no (by decide +kernel), ep]
  dsimp only
  rw [provableQ, eq]
  simp [far, Succeeds]

private theorem probable_of {s₀ s₁ s₂ s₃ s₄ : BitVec 16} {r₁ r₂ r₃ r₄ c₁ c₂ c₃ c₄ a b Xp Xq suits lengths}
    (h : ST_Random_Prime rigged 141 s₀ = some (r₁, s₁, c₁) ∧ ST_Random_Prime rigged 142 s₁ = some (r₂, s₂, c₂) ∧
      ST_Random_Prime rigged 141 s₂ = some (r₃, s₃, c₃) ∧ ST_Random_Prime rigged 142 s₃ = some (r₄, s₄, c₄))
    (far : ((probablePrimeFactor r₁ r₂ 2048 65537 a Xp).bind id).any fun (p, X) =>
      ((probablePrimeFactor r₃ r₄ 2048 65537 b (Xq 0)).bind id).any fun (q, Y) => !close 2048 p q && !close 2048 X Y) :
    Succeeds (probableWithProvable rigged 2048 65537 8 s₀ a b 141 142 141 142 Xp Xq suits lengths) := by
  simp only [Option.any_eq_true, Option.bind_eq_some_iff, id, Bool.and_eq_true, Bool.not_eq_true'] at far
  obtain ⟨⟨p, X⟩, ⟨_, hp, rfl⟩, ⟨q, Y⟩, ⟨_, hq, rfl⟩, far⟩ := far
  rw [probableWithProvable, if_no (by decide), if_no (by decide +kernel), if_no (by decide), h.1]
  dsimp only
  rw [h.2.1]
  simp only [hp, Option.bind_eq_bind, Option.bind_some]
  rw [probableWithProvable.q, h.2.2.1]
  dsimp only
  rw [h.2.2.2]
  simp [hq, far, Succeeds]

private theorem constructions : top 1 1 0 = some (14, 74) ∧ top 1 1 74 = some (12, 148) := by
  unfold top Provable_Prime_Construction Provable_Prime_Construction.construct Provable_Prime_Construction.auxiliary
  rw [quick_eq]; decide +kernel

private theorem constructions' : top 141 142 148 = some (15, 250) ∧ top 141 142 250 = some (11, 352) := by
  unfold top Provable_Prime_Construction Provable_Prime_Construction.construct Provable_Prime_Construction.auxiliary
  rw [quick_eq]; decide +kernel

private theorem auxiliaries :
    ST_Random_Prime rigged 141 352#16 = some (⟨1445370166560252584257777456454890936044119, by decide⟩, 366#16, 4) ∧
    ST_Random_Prime rigged 142 366#16 = some (⟨3600131420456166622439207361838086057222553, by decide⟩, 380#16, 4) ∧
    ST_Random_Prime rigged 141 380#16 = some (⟨2052252488323991887636550175227119796834953, by decide⟩, 394#16, 4) ∧
    ST_Random_Prime rigged 142 394#16 = some (⟨3248704447791217087293909065806902598483747, by decide⟩, 408#16, 4) := by
  rw [quick_eq]; decide +kernel

/-- A.1.2.2, A.1.4, B.10: SUCCESS at 2048 bits. -/
theorem provableMethods : Succeeds (provablePrimes rigged 2048 65537 8 0#16 (by decide)) ∧
    Succeeds (provableWithProvable rigged 2048 65537 8 148#16 141 142 141 142 (by decide)
      (by simp [TableA1, Lengths.Provable])) := by
  rw [(provable_eq ..).1, (provable_eq ..).2]
  exact ⟨provable_of constructions.1 constructions.2 (by decide),
    provable_of constructions'.1 constructions'.2 (by decide)⟩

/-- A.1.3, A.1.5, A.1.6: SUCCESS at 2048 bits. -/
theorem probableMethods :
    Succeeds (probablePrimes 2048 65537 none (some ⟨3, by decide⟩) (fun _ => ⟨.replicate _ 1, lenient⟩)
      (fun _ => ⟨(Vector.replicate _ 1).set 2 0, lenient⟩)) ∧
    Succeeds (probableWithProvable rigged 2048 65537 8 352#16 none (some ⟨3, by decide⟩) 141 142 141 142
      (start 6) (fun _ => start 7) (by decide) (by simp [TableA1, Lengths.Probable])) ∧
    Succeeds (probableWithProbable 2048 65537 none (some ⟨3, by decide⟩) (search 1) (search 3) (start 6)
      (fun _ => search 5) (fun _ => search 7) (fun _ => start 7) (by decide)
      (by simp [TableA1, Lengths.Probable])) := by
  refine ⟨?_, probable_of auxiliaries ?_, ?_⟩
  · unfold probablePrimes probableP probableQ; decide +kernel
  · unfold probablePrimeFactor probablePrimeFactor.search; decide +kernel
  · unfold probableWithProbable probableWithProbable.q Search.prime firstPrime probablePrimeFactor
      probablePrimeFactor.search
    decide +kernel

end Standards.Fips186.Example
