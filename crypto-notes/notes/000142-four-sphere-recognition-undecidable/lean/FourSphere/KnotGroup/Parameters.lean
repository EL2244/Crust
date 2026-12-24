import FourSphere.KnotGroup.Relations

/-!
# The periods and the exponent exist

There are infinitely many primes, and the Chinese remainder theorem gives `k`.
-/
namespace FourSphere

/-- For any words `κᵢ` there are periods and an exponent as the paper requires. -/
theorem exists_parameters {m : ℕ} (κ : Fin m → FreeGroup Letter) : ∃ p : Parameters m, p.κ = κ := by
  obtain ⟨q, mono, prime, large⟩ : ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ i, (q i).Prime) ∧ ∀ i, 7 ≤ q i :=
    ⟨fun i => Nat.nth Nat.Prime (i + 5), fun _ _ lt => Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega),
      fun _ => Nat.prime_nth_prime _, fun i => le_trans (by omega) (Nat.add_two_le_nth_prime (i + 5))⟩
  let period : Block m → ℕ := fun | .V | .Z => 3 | .A => q 0 | .B => q 1 | .C => q 2 | .E => q 3 | .D i => q (i + 4)
  -- The switch needs no congruence, so its place is taken by the modulus 2.
  let modulus : Block m → ℕ := fun | .V => 2 | J => period J
  have primes (J) : (period J).Prime := by cases J <;> first | exact Nat.prime_three | exact prime _
  have primes' (J) : (modulus J).Prime := by
    cases J <;> first | exact Nat.prime_two | exact Nat.prime_three | exact prime _
  have inj (J J') (eq : modulus J = modulus J') : J = J' := by
    cases J <;> cases J' <;> simp only [modulus, period, mono.injective.eq_iff] at eq <;> grind
  obtain ⟨k, hk⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun J => Ideal.span {(modulus J : ℤ)})
    (fun J J' ne => (Ideal.isCoprime_span_singleton_iff ..).2 <|
      Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes (primes' J) (primes' J')).2 (mt (inj J J') ne)))
    fun | .C => 6 | .D _ => 0 | _ => 1
  replace hk (J) := Ideal.mem_span_singleton.1 (hk J)
  refine ⟨⟨κ, period, k, rfl, rfl, fun J => ?_, primes, fun J J' h h' eq => inj J J' ?_, ?_, ?_, hk .C,
    fun i => by simpa using hk (.D i)⟩, rfl⟩
  · cases J <;> simp [period, large]
  · simpa only [modulus] using eq
  · have : 2 ∣ k - 1 := hk .V
    omega
  · simp only [List.forall_mem_cons]
    exact ⟨hk .Z, hk .A, hk .B, nofun⟩

end FourSphere
