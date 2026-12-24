import Standards.Rfc7516Second
import Theorems.Rfc7515Second.Mathematics

/-! # RFC 7516, second text: the serialization as a partial equivalence, decryption as a relation -/
namespace Standards.Rfc7516Second
open Rfc7515Second Format
variable {n : ℕ}

/-! ## 5 -/

/-- The parameter determines the Protected Header's encoding and the AAD. -/
theorem additionalData_inj {P P' aad aad'} (e : additionalData P aad = additionalData P' aad') :
    encodedHeader P = encodedHeader P' ∧ aad = aad' := by
  have header (P) : period ∉ encodedHeader P := by cases P; exacts [List.not_mem_nil, (not_mem_BASE64URL _).1]
  have split (P aad) : (encodedHeader P ++ if aad = [] then [] else period :: BASE64URL aad).splitOn period =
      encodedHeader P :: if aad = [] then [] else [BASE64URL aad] := by
    rw [← List.splitOn_intercalate (ls := _ :: _) period _ (by simp)]
    · split <;> simp [List.intercalate]
    · split <;> simp [header, not_mem_BASE64URL]
  simp only [additionalData, ← UTF8_ascii] at e
  have := congrArg (List.splitOn period)
    (((bijective_iff.1 utf8_bijective).1.comp (bijective_iff.1 ascii_bijective).1).injective e)
  rw [split, split, List.cons.injEq] at this
  refine ⟨this.1, ?_⟩
  by_cases h : aad = [] <;> by_cases h' : aad' = [] <;> simp_all
  exact (bijective_iff.1 base64url_bijective).1.injective this.2

/-! ## 5.1 -/

theorem common_eq_some {α : Type} [DecidableEq α] {l : List α} {a} : common l = some a ↔ l ≠ [] ∧ ∀ b ∈ l, b = a := by
  cases l <;> simp [common, Option.filter_eq_some_iff]

/-! ## 5.2 -/

/-- Substitution changes no result of a recipient that would succeed without it. -/
theorem receive_substitute {mode : KeyManagement} {X} {CEK : Vector Byte n} (e : mode.receive none X = .ok CEK) (s) :
    mode.receive s X = .ok CEK := by
  simp only [KeyManagement.receive, eq_ok, toOption_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at *
  obtain ⟨_ | decrypt, a, e⟩ := e
  · exact ⟨_, a, e⟩
  · refine ⟨_, a, ?_⟩
    simp only [toOption_require] at *
    cases h : (decrypt X >>= sized .invalid n).toOption <;> simp_all

/-- A recipient recovers the CEK if it determines the same key, or if its cipher undoes the producer's. -/
theorem receive_send {producer recipient : KeyManagement} {r s} {CEK : Vector Byte n} {X}
    (direct : ∀ K, producer.effect = .ok (.inl K) → recipient.effect = .ok (.inl K))
    (carried : ∀ E, producer.effect = .ok (.inr E) →
      ∃ D, recipient.effect = .ok (.inr D) ∧ ∀ K C, E K = .ok C → D C = .ok K)
    (e : producer.send r = .ok (CEK, X)) : recipient.receive s X = .ok CEK := by
  simp only [KeyManagement.send, eq_ok, toOption_bind, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨K | E, a, e⟩ := e
  · simp only [toOption_bind, toOption_pure, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at e
    obtain ⟨_, e, rfl, rfl⟩ := e
    rw [KeyManagement.receive, direct K (eq_ok.2 a), eq_ok]; exact e
  · simp only [toOption_bind, toOption_pure, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
      Prod.mk.injEq] at e
    obtain ⟨_, -, _, e, rfl, rfl⟩ := e
    obtain ⟨D, hD, inverse⟩ := carried E (eq_ok.2 a)
    rw [KeyManagement.receive, hD, eq_ok]
    simp [bind, Except.bind, inverse _ _ (eq_ok.2 e), sized, length, require, Except.toOption,
      pure, Except.pure, ← Vector.toList_inj]

/-! ## 7.1 -/

theorem compact_bijective : compact.Bijective := (segments_bijective 5).comp fun ⟨⟨v⟩, hv⟩ ⟨_, _, _, _, _⟩ => by
  match v, hv with | [_, _, _, _, _], _ => simp [Option.bind_eq_some_iff, utf8_bijective _]

/-! ## 9 -/

theorem count_segments {n} (v : Vector Bytes (n + 1)) : ((segments (n + 1)).write v).toList.count '.' = n := by
  have (l : List Bytes) : ((l.map BASE64URL).intersperse [period]).flatten.count period = l.length - 1 := by
    induction l with
    | nil => rfl
    | cons a l ih => cases l <;> simp_all [List.count_eq_zero.2 (not_mem_BASE64URL _).1]
  refine .trans ?_ ((this v.toList).trans (by simp))
  simp only [segments, comp, ascii, String.toList_ofList, Function.comp]
  exact List.count_map_of_injective _ _ (bijective_iff.1 character_bijective).1.injective period

/-- The first method recognizes what the compact serializations write. -/
theorem byPeriods_compact (c : Rfc7515Second.Compact) (c' : Compact) :
    Kind.byPeriods (Rfc7515Second.compact.write c) = some .JWS ∧ Kind.byPeriods (compact.write c') = some .JWE := by
  simp only [Kind.byPeriods, Rfc7515Second.compact, compact, comp, Function.comp, count_segments]; decide

end Standards.Rfc7516Second
