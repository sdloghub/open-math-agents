import OMAReductions.R_oeis_a008621_R1_H2_R1
import Mathlib.Tactic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# Primes on both sides of n² in adjacent pronic intervals

Source: https://oeis.org/A008621
Credit: @sdloghub.

The finite certificate covers 451 ≤ n ≤ 1476. Each explicit witness
is checked against the original inequalities and certified prime by Lean.
Beyond this range only long consecutive prime gaps near square and pronic
boundaries need to be checked.
-/

namespace OMA.R_oeis_a008621_R1_H2_R1_H2_R1

private theorem covered_451_475 (n : ℕ) (hLower : 451 ≤ n)
    (hUpper : n ≤ 475) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨203393, by norm_num, by decide, by decide⟩, ⟨203417, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨204301, by norm_num, by decide, by decide⟩, ⟨204311, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨205201, by norm_num, by decide, by decide⟩, ⟨205211, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨206083, by norm_num, by decide, by decide⟩, ⟨206123, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨207017, by norm_num, by decide, by decide⟩, ⟨207029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨207931, by norm_num, by decide, by decide⟩, ⟨207941, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨208843, by norm_num, by decide, by decide⟩, ⟨208877, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨209743, by norm_num, by decide, by decide⟩, ⟨209767, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨210671, by norm_num, by decide, by decide⟩, ⟨210709, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨211597, by norm_num, by decide, by decide⟩, ⟨211619, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨212507, by norm_num, by decide, by decide⟩, ⟨212557, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨213407, by norm_num, by decide, by decide⟩, ⟨213449, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨214363, by norm_num, by decide, by decide⟩, ⟨214373, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨215279, by norm_num, by decide, by decide⟩, ⟨215297, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨216217, by norm_num, by decide, by decide⟩, ⟨216233, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨217121, by norm_num, by decide, by decide⟩, ⟨217157, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨218087, by norm_num, by decide, by decide⟩, ⟨218107, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨219019, by norm_num, by decide, by decide⟩, ⟨219031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨219959, by norm_num, by decide, by decide⟩, ⟨219971, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨220897, by norm_num, by decide, by decide⟩, ⟨220901, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨221831, by norm_num, by decide, by decide⟩, ⟨221849, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨222779, by norm_num, by decide, by decide⟩, ⟨222787, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨223711, by norm_num, by decide, by decide⟩, ⟨223747, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨224669, by norm_num, by decide, by decide⟩, ⟨224677, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨225619, by norm_num, by decide, by decide⟩, ⟨225629, by norm_num, by decide, by decide⟩⟩

private theorem covered_476_500 (n : ℕ) (hLower : 476 ≤ n)
    (hUpper : n ≤ 500) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨226571, by norm_num, by decide, by decide⟩, ⟨226601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨227519, by norm_num, by decide, by decide⟩, ⟨227531, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨228479, by norm_num, by decide, by decide⟩, ⟨228509, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨229433, by norm_num, by decide, by decide⟩, ⟨229459, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨230393, by norm_num, by decide, by decide⟩, ⟨230431, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨231359, by norm_num, by decide, by decide⟩, ⟨231367, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨232307, by norm_num, by decide, by decide⟩, ⟨232333, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨233279, by norm_num, by decide, by decide⟩, ⟨233293, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨234239, by norm_num, by decide, by decide⟩, ⟨234259, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨235211, by norm_num, by decide, by decide⟩, ⟨235231, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨236167, by norm_num, by decide, by decide⟩, ⟨236207, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨237163, by norm_num, by decide, by decide⟩, ⟨237173, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨238141, by norm_num, by decide, by decide⟩, ⟨238151, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨239119, by norm_num, by decide, by decide⟩, ⟨239137, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨240089, by norm_num, by decide, by decide⟩, ⟨240101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨241079, by norm_num, by decide, by decide⟩, ⟨241093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨242059, by norm_num, by decide, by decide⟩, ⟨242069, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨243031, by norm_num, by decide, by decide⟩, ⟨243073, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨244033, by norm_num, by decide, by decide⟩, ⟨244043, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨245023, by norm_num, by decide, by decide⟩, ⟨245029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨246011, by norm_num, by decide, by decide⟩, ⟨246017, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨247007, by norm_num, by decide, by decide⟩, ⟨247031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨247999, by norm_num, by decide, by decide⟩, ⟨248021, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨248987, by norm_num, by decide, by decide⟩, ⟨249017, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨249989, by norm_num, by decide, by decide⟩, ⟨250007, by norm_num, by decide, by decide⟩⟩

private theorem covered_501_525 (n : ℕ) (hLower : 501 ≤ n)
    (hUpper : n ≤ 525) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨250993, by norm_num, by decide, by decide⟩, ⟨251003, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨252001, by norm_num, by decide, by decide⟩, ⟨252013, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨253003, by norm_num, by decide, by decide⟩, ⟨253013, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨254003, by norm_num, by decide, by decide⟩, ⟨254021, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨255023, by norm_num, by decide, by decide⟩, ⟨255043, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨256033, by norm_num, by decide, by decide⟩, ⟨256049, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨257017, by norm_num, by decide, by decide⟩, ⟨257053, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨258061, by norm_num, by decide, by decide⟩, ⟨258067, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨259033, by norm_num, by decide, by decide⟩, ⟨259099, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨260089, by norm_num, by decide, by decide⟩, ⟨260111, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨261101, by norm_num, by decide, by decide⟩, ⟨261127, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨262139, by norm_num, by decide, by decide⟩, ⟨262147, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨263167, by norm_num, by decide, by decide⟩, ⟨263171, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨264179, by norm_num, by decide, by decide⟩, ⟨264211, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨265207, by norm_num, by decide, by decide⟩, ⟨265231, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨266239, by norm_num, by decide, by decide⟩, ⟨266261, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨267277, by norm_num, by decide, by decide⟩, ⟨267299, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨268297, by norm_num, by decide, by decide⟩, ⟨268343, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨269351, by norm_num, by decide, by decide⟩, ⟨269377, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨270379, by norm_num, by decide, by decide⟩, ⟨270407, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨271429, by norm_num, by decide, by decide⟩, ⟨271451, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨272477, by norm_num, by decide, by decide⟩, ⟨272507, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨273527, by norm_num, by decide, by decide⟩, ⟨273551, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨274529, by norm_num, by decide, by decide⟩, ⟨274579, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨275623, by norm_num, by decide, by decide⟩, ⟨275641, by norm_num, by decide, by decide⟩⟩

private theorem covered_526_550 (n : ℕ) (hLower : 526 ≤ n)
    (hUpper : n ≤ 550) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨276673, by norm_num, by decide, by decide⟩, ⟨276707, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨277703, by norm_num, by decide, by decide⟩, ⟨277741, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨278767, by norm_num, by decide, by decide⟩, ⟨278801, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨279823, by norm_num, by decide, by decide⟩, ⟨279847, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨280897, by norm_num, by decide, by decide⟩, ⟨280909, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨281959, by norm_num, by decide, by decide⟩, ⟨281971, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨283009, by norm_num, by decide, by decide⟩, ⟨283027, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨284083, by norm_num, by decide, by decide⟩, ⟨284093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨285151, by norm_num, by decide, by decide⟩, ⟨285161, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨286199, by norm_num, by decide, by decide⟩, ⟨286243, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨287291, by norm_num, by decide, by decide⟩, ⟨287297, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨288361, by norm_num, by decide, by decide⟩, ⟨288383, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨289439, by norm_num, by decide, by decide⟩, ⟨289453, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨290509, by norm_num, by decide, by decide⟩, ⟨290527, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨291569, by norm_num, by decide, by decide⟩, ⟨291619, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨292679, by norm_num, by decide, by decide⟩, ⟨292693, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨293749, by norm_num, by decide, by decide⟩, ⟨293767, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨294829, by norm_num, by decide, by decide⟩, ⟨294859, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨295909, by norm_num, by decide, by decide⟩, ⟨295937, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨297023, by norm_num, by decide, by decide⟩, ⟨297049, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨298099, by norm_num, by decide, by decide⟩, ⟨298153, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨299197, by norm_num, by decide, by decide⟩, ⟨299213, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨300301, by norm_num, by decide, by decide⟩, ⟨300317, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨301381, by norm_num, by decide, by decide⟩, ⟨301403, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨302483, by norm_num, by decide, by decide⟩, ⟨302507, by norm_num, by decide, by decide⟩⟩

private theorem covered_551_575 (n : ℕ) (hLower : 551 ≤ n)
    (hUpper : n ≤ 575) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨303593, by norm_num, by decide, by decide⟩, ⟨303613, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨304687, by norm_num, by decide, by decide⟩, ⟨304709, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨305803, by norm_num, by decide, by decide⟩, ⟨305821, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨306913, by norm_num, by decide, by decide⟩, ⟨306919, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨308017, by norm_num, by decide, by decide⟩, ⟨308027, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨309131, by norm_num, by decide, by decide⟩, ⟨309137, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨310243, by norm_num, by decide, by decide⟩, ⟨310273, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨311359, by norm_num, by decide, by decide⟩, ⟨311371, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨312469, by norm_num, by decide, by decide⟩, ⟨312509, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨313597, by norm_num, by decide, by decide⟩, ⟨313603, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨314719, by norm_num, by decide, by decide⟩, ⟨314723, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨315829, by norm_num, by decide, by decide⟩, ⟨315851, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨316961, by norm_num, by decide, by decide⟩, ⟨316991, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨318077, by norm_num, by decide, by decide⟩, ⟨318103, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨319223, by norm_num, by decide, by decide⟩, ⟨319237, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨320339, by norm_num, by decide, by decide⟩, ⟨320377, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨321469, by norm_num, by decide, by decide⟩, ⟨321509, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨322613, by norm_num, by decide, by decide⟩, ⟨322627, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨323759, by norm_num, by decide, by decide⟩, ⟨323767, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨324893, by norm_num, by decide, by decide⟩, ⟨324901, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨326023, by norm_num, by decide, by decide⟩, ⟨326057, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨327179, by norm_num, by decide, by decide⟩, ⟨327193, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨328327, by norm_num, by decide, by decide⟩, ⟨328331, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨329473, by norm_num, by decide, by decide⟩, ⟨329489, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨330623, by norm_num, by decide, by decide⟩, ⟨330641, by norm_num, by decide, by decide⟩⟩

private theorem covered_576_600 (n : ℕ) (hLower : 576 ≤ n)
    (hUpper : n ≤ 600) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨331769, by norm_num, by decide, by decide⟩, ⟨331777, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨332921, by norm_num, by decide, by decide⟩, ⟨332933, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨334069, by norm_num, by decide, by decide⟩, ⟨334093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨335221, by norm_num, by decide, by decide⟩, ⟨335249, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨336397, by norm_num, by decide, by decide⟩, ⟨336403, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨337543, by norm_num, by decide, by decide⟩, ⟨337583, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨338717, by norm_num, by decide, by decide⟩, ⟨338731, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨339887, by norm_num, by decide, by decide⟩, ⟨339907, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨341041, by norm_num, by decide, by decide⟩, ⟨341057, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨342211, by norm_num, by decide, by decide⟩, ⟨342233, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨343393, by norm_num, by decide, by decide⟩, ⟨343411, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨344567, by norm_num, by decide, by decide⟩, ⟨344587, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨345739, by norm_num, by decide, by decide⟩, ⟨345749, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨346903, by norm_num, by decide, by decide⟩, ⟨346933, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨348097, by norm_num, by decide, by decide⟩, ⟨348149, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨349241, by norm_num, by decide, by decide⟩, ⟨349291, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨350459, by norm_num, by decide, by decide⟩, ⟨350503, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨351643, by norm_num, by decide, by decide⟩, ⟨351653, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨352831, by norm_num, by decide, by decide⟩, ⟨352837, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨354023, by norm_num, by decide, by decide⟩, ⟨354031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨355211, by norm_num, by decide, by decide⟩, ⟨355261, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨356399, by norm_num, by decide, by decide⟩, ⟨356441, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨357593, by norm_num, by decide, by decide⟩, ⟨357611, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨358793, by norm_num, by decide, by decide⟩, ⟨358811, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨359987, by norm_num, by decide, by decide⟩, ⟨360007, by norm_num, by decide, by decide⟩⟩

private theorem covered_601_625 (n : ℕ) (hLower : 601 ≤ n)
    (hUpper : n ≤ 625) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨361183, by norm_num, by decide, by decide⟩, ⟨361211, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨362393, by norm_num, by decide, by decide⟩, ⟨362407, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨363589, by norm_num, by decide, by decide⟩, ⟨363611, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨364801, by norm_num, by decide, by decide⟩, ⟨364829, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨366019, by norm_num, by decide, by decide⟩, ⟨366029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨367231, by norm_num, by decide, by decide⟩, ⟨367243, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨368447, by norm_num, by decide, by decide⟩, ⟨368453, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨369661, by norm_num, by decide, by decide⟩, ⟨369673, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨370879, by norm_num, by decide, by decide⟩, ⟨370883, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨372067, by norm_num, by decide, by decide⟩, ⟨372107, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨373301, by norm_num, by decide, by decide⟩, ⟨373327, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨374537, by norm_num, by decide, by decide⟩, ⟨374557, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨375761, by norm_num, by decide, by decide⟩, ⟨375773, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨376969, by norm_num, by decide, by decide⟩, ⟨377011, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨378223, by norm_num, by decide, by decide⟩, ⟨378229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨379451, by norm_num, by decide, by decide⟩, ⟨379459, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨380657, by norm_num, by decide, by decide⟩, ⟨380707, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨381917, by norm_num, by decide, by decide⟩, ⟨381937, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨383153, by norm_num, by decide, by decide⟩, ⟨383171, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨384383, by norm_num, by decide, by decide⟩, ⟨384403, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨385639, by norm_num, by decide, by decide⟩, ⟨385657, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨386851, by norm_num, by decide, by decide⟩, ⟨386887, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨388117, by norm_num, by decide, by decide⟩, ⟨388133, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨389369, by norm_num, by decide, by decide⟩, ⟨389381, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨390581, by norm_num, by decide, by decide⟩, ⟨390647, by norm_num, by decide, by decide⟩⟩

private theorem covered_626_650 (n : ℕ) (hLower : 626 ≤ n)
    (hUpper : n ≤ 650) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨391873, by norm_num, by decide, by decide⟩, ⟨391879, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨393121, by norm_num, by decide, by decide⟩, ⟨393137, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨394369, by norm_num, by decide, by decide⟩, ⟨394393, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨395627, by norm_num, by decide, by decide⟩, ⟨395657, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨396887, by norm_num, by decide, by decide⟩, ⟨396919, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨398149, by norm_num, by decide, by decide⟩, ⟨398171, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨399409, by norm_num, by decide, by decide⟩, ⟨399433, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨400681, by norm_num, by decide, by decide⟩, ⟨400703, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨401953, by norm_num, by decide, by decide⟩, ⟨401957, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨403219, by norm_num, by decide, by decide⟩, ⟨403241, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨404489, by norm_num, by decide, by decide⟩, ⟨404497, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨405767, by norm_num, by decide, by decide⟩, ⟨405781, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨407023, by norm_num, by decide, by decide⟩, ⟨407047, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨408311, by norm_num, by decide, by decide⟩, ⟨408337, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨409597, by norm_num, by decide, by decide⟩, ⟨409609, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨410857, by norm_num, by decide, by decide⟩, ⟨410899, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨412157, by norm_num, by decide, by decide⟩, ⟨412171, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨413443, by norm_num, by decide, by decide⟩, ⟨413461, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨414731, by norm_num, by decide, by decide⟩, ⟨414737, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨416023, by norm_num, by decide, by decide⟩, ⟨416071, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨417311, by norm_num, by decide, by decide⟩, ⟨417317, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨418603, by norm_num, by decide, by decide⟩, ⟨418631, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨419893, by norm_num, by decide, by decide⟩, ⟨419921, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨421189, by norm_num, by decide, by decide⟩, ⟨421207, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨422479, by norm_num, by decide, by decide⟩, ⟨422537, by norm_num, by decide, by decide⟩⟩

private theorem covered_451_650 (n : ℕ) (hLower : 451 ≤ n)
    (hUpper : n ≤ 650) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  by_cases hCut475 : n ≤ 475
  · exact covered_451_475 n (by omega) hCut475
  by_cases hCut500 : n ≤ 500
  · exact covered_476_500 n (by omega) hCut500
  by_cases hCut525 : n ≤ 525
  · exact covered_501_525 n (by omega) hCut525
  by_cases hCut550 : n ≤ 550
  · exact covered_526_550 n (by omega) hCut550
  by_cases hCut575 : n ≤ 575
  · exact covered_551_575 n (by omega) hCut575
  by_cases hCut600 : n ≤ 600
  · exact covered_576_600 n (by omega) hCut600
  by_cases hCut625 : n ≤ 625
  · exact covered_601_625 n (by omega) hCut625
  exact covered_626_650 n (by omega) hUpper

private theorem covered_651_675 (n : ℕ) (hLower : 651 ≤ n)
    (hUpper : n ≤ 675) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨423791, by norm_num, by decide, by decide⟩, ⟨423803, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨425101, by norm_num, by decide, by decide⟩, ⟨425107, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨426407, by norm_num, by decide, by decide⟩, ⟨426421, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨427711, by norm_num, by decide, by decide⟩, ⟨427717, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨429017, by norm_num, by decide, by decide⟩, ⟨429043, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨430333, by norm_num, by decide, by decide⟩, ⟨430343, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨431621, by norm_num, by decide, by decide⟩, ⟨431657, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨432961, by norm_num, by decide, by decide⟩, ⟨432979, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨434267, by norm_num, by decide, by decide⟩, ⟨434293, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨435593, by norm_num, by decide, by decide⟩, ⟨435619, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨436913, by norm_num, by decide, by decide⟩, ⟨436957, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨438241, by norm_num, by decide, by decide⟩, ⟨438253, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨439567, by norm_num, by decide, by decide⟩, ⟨439573, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨440893, by norm_num, by decide, by decide⟩, ⟨440903, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨442217, by norm_num, by decide, by decide⟩, ⟨442229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨443551, by norm_num, by decide, by decide⟩, ⟨443561, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨444887, by norm_num, by decide, by decide⟩, ⟨444893, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨446221, by norm_num, by decide, by decide⟩, ⟨446227, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨447541, by norm_num, by decide, by decide⟩, ⟨447569, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨448883, by norm_num, by decide, by decide⟩, ⟨448907, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨450239, by norm_num, by decide, by decide⟩, ⟨450257, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨451579, by norm_num, by decide, by decide⟩, ⟨451601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨452923, by norm_num, by decide, by decide⟩, ⟨452953, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨454253, by norm_num, by decide, by decide⟩, ⟨454277, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨455603, by norm_num, by decide, by decide⟩, ⟨455627, by norm_num, by decide, by decide⟩⟩

private theorem covered_676_700 (n : ℕ) (hLower : 676 ≤ n)
    (hUpper : n ≤ 700) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨456959, by norm_num, by decide, by decide⟩, ⟨456979, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨458327, by norm_num, by decide, by decide⟩, ⟨458333, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨459677, by norm_num, by decide, by decide⟩, ⟨459691, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨461017, by norm_num, by decide, by decide⟩, ⟨461051, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨462377, by norm_num, by decide, by decide⟩, ⟨462401, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨463753, by norm_num, by decide, by decide⟩, ⟨463763, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨465119, by norm_num, by decide, by decide⟩, ⟨465133, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨466483, by norm_num, by decide, by decide⟩, ⟨466517, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨467833, by norm_num, by decide, by decide⟩, ⟨467867, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨469219, by norm_num, by decide, by decide⟩, ⟨469229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨470593, by norm_num, by decide, by decide⟩, ⟨470597, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨471959, by norm_num, by decide, by decide⟩, ⟨471997, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨473327, by norm_num, by decide, by decide⟩, ⟨473351, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨474709, by norm_num, by decide, by decide⟩, ⟨474737, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨476089, by norm_num, by decide, by decide⟩, ⟨476101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨477469, by norm_num, by decide, by decide⟩, ⟨477497, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨478861, by norm_num, by decide, by decide⟩, ⟨478871, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨480209, by norm_num, by decide, by decide⟩, ⟨480287, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨481633, by norm_num, by decide, by decide⟩, ⟨481639, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨483017, by norm_num, by decide, by decide⟩, ⟨483031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨484411, by norm_num, by decide, by decide⟩, ⟨484417, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨485777, by norm_num, by decide, by decide⟩, ⟨485819, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨487187, by norm_num, by decide, by decide⟩, ⟨487211, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨488573, by norm_num, by decide, by decide⟩, ⟨488603, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨489989, by norm_num, by decide, by decide⟩, ⟨490001, by norm_num, by decide, by decide⟩⟩

private theorem covered_701_725 (n : ℕ) (hLower : 701 ≤ n)
    (hUpper : n ≤ 725) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨491377, by norm_num, by decide, by decide⟩, ⟨491417, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨492799, by norm_num, by decide, by decide⟩, ⟨492839, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨494191, by norm_num, by decide, by decide⟩, ⟨494213, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨495613, by norm_num, by decide, by decide⟩, ⟨495617, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨497017, by norm_num, by decide, by decide⟩, ⟨497041, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨498409, by norm_num, by decide, by decide⟩, ⟨498439, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨499819, by norm_num, by decide, by decide⟩, ⟨499853, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨501257, by norm_num, by decide, by decide⟩, ⟨501271, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨502669, by norm_num, by decide, by decide⟩, ⟨502687, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨504073, by norm_num, by decide, by decide⟩, ⟨504103, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨505513, by norm_num, by decide, by decide⟩, ⟨505523, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨506941, by norm_num, by decide, by decide⟩, ⟨506963, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨508367, by norm_num, by decide, by decide⟩, ⟨508373, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨509783, by norm_num, by decide, by decide⟩, ⟨509797, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨511223, by norm_num, by decide, by decide⟩, ⟨511237, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨512641, by norm_num, by decide, by decide⟩, ⟨512657, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨514081, by norm_num, by decide, by decide⟩, ⟨514093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨515519, by norm_num, by decide, by decide⟩, ⟨515539, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨516959, by norm_num, by decide, by decide⟩, ⟨516973, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨518389, by norm_num, by decide, by decide⟩, ⟨518411, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨519817, by norm_num, by decide, by decide⟩, ⟨519863, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨521281, by norm_num, by decide, by decide⟩, ⟨521299, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨522719, by norm_num, by decide, by decide⟩, ⟨522737, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨524171, by norm_num, by decide, by decide⟩, ⟨524189, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨525607, by norm_num, by decide, by decide⟩, ⟨525641, by norm_num, by decide, by decide⟩⟩

private theorem covered_726_750 (n : ℕ) (hLower : 726 ≤ n)
    (hUpper : n ≤ 750) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨527071, by norm_num, by decide, by decide⟩, ⟨527081, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨528527, by norm_num, by decide, by decide⟩, ⟨528559, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨529981, by norm_num, by decide, by decide⟩, ⟨529987, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨531383, by norm_num, by decide, by decide⟩, ⟨531457, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨532867, by norm_num, by decide, by decide⟩, ⟨532907, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨534341, by norm_num, by decide, by decide⟩, ⟨534367, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨535811, by norm_num, by decide, by decide⟩, ⟨535849, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨537287, by norm_num, by decide, by decide⟩, ⟨537307, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨538751, by norm_num, by decide, by decide⟩, ⟨538763, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨540217, by norm_num, by decide, by decide⟩, ⟨540233, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨541693, by norm_num, by decide, by decide⟩, ⟨541699, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨543163, by norm_num, by decide, by decide⟩, ⟨543187, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨544631, by norm_num, by decide, by decide⟩, ⟨544651, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨546109, by norm_num, by decide, by decide⟩, ⟨546137, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨547583, by norm_num, by decide, by decide⟩, ⟨547601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨549071, by norm_num, by decide, by decide⟩, ⟨549089, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨550553, by norm_num, by decide, by decide⟩, ⟨550577, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨552047, by norm_num, by decide, by decide⟩, ⟨552053, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨553529, by norm_num, by decide, by decide⟩, ⟨553543, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨554977, by norm_num, by decide, by decide⟩, ⟨555029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨556513, by norm_num, by decide, by decide⟩, ⟨556519, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨558007, by norm_num, by decide, by decide⟩, ⟨558017, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨559483, by norm_num, by decide, by decide⟩, ⟨559511, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨560977, by norm_num, by decide, by decide⟩, ⟨561019, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨562493, by norm_num, by decide, by decide⟩, ⟨562501, by norm_num, by decide, by decide⟩⟩

private theorem covered_751_775 (n : ℕ) (hLower : 751 ≤ n)
    (hUpper : n ≤ 775) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨563999, by norm_num, by decide, by decide⟩, ⟨564013, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨565489, by norm_num, by decide, by decide⟩, ⟨565507, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨566999, by norm_num, by decide, by decide⟩, ⟨567011, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨568493, by norm_num, by decide, by decide⟩, ⟨568523, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨570013, by norm_num, by decide, by decide⟩, ⟨570029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨571531, by norm_num, by decide, by decide⟩, ⟨571541, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨573047, by norm_num, by decide, by decide⟩, ⟨573101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨574547, by norm_num, by decide, by decide⟩, ⟨574597, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨576049, by norm_num, by decide, by decide⟩, ⟨576089, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨577589, by norm_num, by decide, by decide⟩, ⟨577601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨579119, by norm_num, by decide, by decide⟩, ⟨579133, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨580639, by norm_num, by decide, by decide⟩, ⟨580663, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨582167, by norm_num, by decide, by decide⟩, ⟨582173, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨583673, by norm_num, by decide, by decide⟩, ⟨583697, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨585217, by norm_num, by decide, by decide⟩, ⟨585251, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨586741, by norm_num, by decide, by decide⟩, ⟨586769, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨588277, by norm_num, by decide, by decide⟩, ⟨588293, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨589811, by norm_num, by decide, by decide⟩, ⟨589829, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨591341, by norm_num, by decide, by decide⟩, ⟨591377, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨592897, by norm_num, by decide, by decide⟩, ⟨592903, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨594427, by norm_num, by decide, by decide⟩, ⟨594449, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨595981, by norm_num, by decide, by decide⟩, ⟨596009, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨597523, by norm_num, by decide, by decide⟩, ⟨597539, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨599069, by norm_num, by decide, by decide⟩, ⟨599087, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨600623, by norm_num, by decide, by decide⟩, ⟨600631, by norm_num, by decide, by decide⟩⟩

private theorem covered_776_800 (n : ℕ) (hLower : 776 ≤ n)
    (hUpper : n ≤ 800) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨602153, by norm_num, by decide, by decide⟩, ⟨602179, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨603719, by norm_num, by decide, by decide⟩, ⟨603731, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨605261, by norm_num, by decide, by decide⟩, ⟨605309, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨606839, by norm_num, by decide, by decide⟩, ⟨606847, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨608393, by norm_num, by decide, by decide⟩, ⟨608401, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨609929, by norm_num, by decide, by decide⟩, ⟨609979, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨611497, by norm_num, by decide, by decide⟩, ⟨611531, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨613061, by norm_num, by decide, by decide⟩, ⟨613097, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨614639, by norm_num, by decide, by decide⟩, ⟨614657, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨616223, by norm_num, by decide, by decide⟩, ⟨616229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨617791, by norm_num, by decide, by decide⟩, ⟨617801, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨619363, by norm_num, by decide, by decide⟩, ⟨619373, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨620933, by norm_num, by decide, by decide⟩, ⟨620947, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨622519, by norm_num, by decide, by decide⟩, ⟨622529, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨624097, by norm_num, by decide, by decide⟩, ⟨624119, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨625663, by norm_num, by decide, by decide⟩, ⟨625697, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨627257, by norm_num, by decide, by decide⟩, ⟨627269, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨628841, by norm_num, by decide, by decide⟩, ⟨628861, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨630433, by norm_num, by decide, by decide⟩, ⟨630451, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨631993, by norm_num, by decide, by decide⟩, ⟨632029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨633613, by norm_num, by decide, by decide⟩, ⟨633623, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨635207, by norm_num, by decide, by decide⟩, ⟨635249, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨636781, by norm_num, by decide, by decide⟩, ⟨636809, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨638371, by norm_num, by decide, by decide⟩, ⟨638423, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨639997, by norm_num, by decide, by decide⟩, ⟨640007, by norm_num, by decide, by decide⟩⟩

private theorem covered_801_825 (n : ℕ) (hLower : 801 ≤ n)
    (hUpper : n ≤ 825) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨641581, by norm_num, by decide, by decide⟩, ⟨641623, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨643199, by norm_num, by decide, by decide⟩, ⟨643213, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨644801, by norm_num, by decide, by decide⟩, ⟨644837, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨646411, by norm_num, by decide, by decide⟩, ⟨646421, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨648019, by norm_num, by decide, by decide⟩, ⟨648029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨649633, by norm_num, by decide, by decide⟩, ⟨649639, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨651247, by norm_num, by decide, by decide⟩, ⟨651251, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨652853, by norm_num, by decide, by decide⟩, ⟨652871, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨654439, by norm_num, by decide, by decide⟩, ⟨654491, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨656077, by norm_num, by decide, by decide⟩, ⟨656113, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨657719, by norm_num, by decide, by decide⟩, ⟨657743, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨659333, by norm_num, by decide, by decide⟩, ⟨659353, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨660949, by norm_num, by decide, by decide⟩, ⟨660973, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨662591, by norm_num, by decide, by decide⟩, ⟨662617, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨664211, by norm_num, by decide, by decide⟩, ⟨664243, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨665843, by norm_num, by decide, by decide⟩, ⟨665857, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨667487, by norm_num, by decide, by decide⟩, ⟨667501, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨669121, by norm_num, by decide, by decide⟩, ⟨669127, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨670739, by norm_num, by decide, by decide⟩, ⟨670763, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨672379, by norm_num, by decide, by decide⟩, ⟨672439, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨674017, by norm_num, by decide, by decide⟩, ⟨674057, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨675643, by norm_num, by decide, by decide⟩, ⟨675713, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨677323, by norm_num, by decide, by decide⟩, ⟨677333, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨678971, by norm_num, by decide, by decide⟩, ⟨678989, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨680623, by norm_num, by decide, by decide⟩, ⟨680633, by norm_num, by decide, by decide⟩⟩

private theorem covered_826_850 (n : ℕ) (hLower : 826 ≤ n)
    (hUpper : n ≤ 850) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨682259, by norm_num, by decide, by decide⟩, ⟨682277, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨683923, by norm_num, by decide, by decide⟩, ⟨683933, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨685547, by norm_num, by decide, by decide⟩, ⟨685591, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨687233, by norm_num, by decide, by decide⟩, ⟨687277, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨688889, by norm_num, by decide, by decide⟩, ⟨688907, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨690553, by norm_num, by decide, by decide⟩, ⟨690583, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨692221, by norm_num, by decide, by decide⟩, ⟨692239, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨693881, by norm_num, by decide, by decide⟩, ⟨693943, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨695509, by norm_num, by decide, by decide⟩, ⟨695561, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨697217, by norm_num, by decide, by decide⟩, ⟨697259, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨698891, by norm_num, by decide, by decide⟩, ⟨698899, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨700561, by norm_num, by decide, by decide⟩, ⟨700571, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨702239, by norm_num, by decide, by decide⟩, ⟨702257, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨703907, by norm_num, by decide, by decide⟩, ⟨703943, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨705559, by norm_num, by decide, by decide⟩, ⟨705613, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨707279, by norm_num, by decide, by decide⟩, ⟨707293, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨708959, by norm_num, by decide, by decide⟩, ⟨708979, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨710641, by norm_num, by decide, by decide⟩, ⟨710663, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨712331, by norm_num, by decide, by decide⟩, ⟨712339, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨713987, by norm_num, by decide, by decide⟩, ⟨714029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨715699, by norm_num, by decide, by decide⟩, ⟨715727, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨717397, by norm_num, by decide, by decide⟩, ⟨717413, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨719101, by norm_num, by decide, by decide⟩, ⟨719119, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨720793, by norm_num, by decide, by decide⟩, ⟨720829, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨722489, by norm_num, by decide, by decide⟩, ⟨722509, by norm_num, by decide, by decide⟩⟩

private theorem covered_651_850 (n : ℕ) (hLower : 651 ≤ n)
    (hUpper : n ≤ 850) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  by_cases hCut675 : n ≤ 675
  · exact covered_651_675 n (by omega) hCut675
  by_cases hCut700 : n ≤ 700
  · exact covered_676_700 n (by omega) hCut700
  by_cases hCut725 : n ≤ 725
  · exact covered_701_725 n (by omega) hCut725
  by_cases hCut750 : n ≤ 750
  · exact covered_726_750 n (by omega) hCut750
  by_cases hCut775 : n ≤ 775
  · exact covered_751_775 n (by omega) hCut775
  by_cases hCut800 : n ≤ 800
  · exact covered_776_800 n (by omega) hCut800
  by_cases hCut825 : n ≤ 825
  · exact covered_801_825 n (by omega) hCut825
  exact covered_826_850 n (by omega) hUpper

private theorem covered_851_875 (n : ℕ) (hLower : 851 ≤ n)
    (hUpper : n ≤ 875) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨724187, by norm_num, by decide, by decide⟩, ⟨724211, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨725897, by norm_num, by decide, by decide⟩, ⟨725909, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨727589, by norm_num, by decide, by decide⟩, ⟨727613, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨729301, by norm_num, by decide, by decide⟩, ⟨729329, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨730999, by norm_num, by decide, by decide⟩, ⟨731033, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨732731, by norm_num, by decide, by decide⟩, ⟨732749, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨734443, by norm_num, by decide, by decide⟩, ⟨734471, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨736159, by norm_num, by decide, by decide⟩, ⟨736181, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨737873, by norm_num, by decide, by decide⟩, ⟨737887, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨739579, by norm_num, by decide, by decide⟩, ⟨739601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨741283, by norm_num, by decide, by decide⟩, ⟨741337, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨743027, by norm_num, by decide, by decide⟩, ⟨743047, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨744767, by norm_num, by decide, by decide⟩, ⟨744791, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨746483, by norm_num, by decide, by decide⟩, ⟨746497, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨748219, by norm_num, by decide, by decide⟩, ⟨748249, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨749941, by norm_num, by decide, by decide⟩, ⟨749971, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨751669, by norm_num, by decide, by decide⟩, ⟨751691, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨753421, by norm_num, by decide, by decide⟩, ⟨753427, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨755147, by norm_num, by decide, by decide⟩, ⟨755171, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨756887, by norm_num, by decide, by decide⟩, ⟨756919, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨758633, by norm_num, by decide, by decide⟩, ⟨758671, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨760373, by norm_num, by decide, by decide⟩, ⟨760411, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨762121, by norm_num, by decide, by decide⟩, ⟨762187, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨763859, by norm_num, by decide, by decide⟩, ⟨763879, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨765623, by norm_num, by decide, by decide⟩, ⟨765649, by norm_num, by decide, by decide⟩⟩

private theorem covered_876_900 (n : ℕ) (hLower : 876 ≤ n)
    (hUpper : n ≤ 900) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨767359, by norm_num, by decide, by decide⟩, ⟨767381, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨769123, by norm_num, by decide, by decide⟩, ⟨769147, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨770881, by norm_num, by decide, by decide⟩, ⟨770897, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨772631, by norm_num, by decide, by decide⟩, ⟨772649, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨774377, by norm_num, by decide, by decide⟩, ⟨774427, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨776159, by norm_num, by decide, by decide⟩, ⟨776173, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨777919, by norm_num, by decide, by decide⟩, ⟨777977, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨779663, by norm_num, by decide, by decide⟩, ⟨779693, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨781453, by norm_num, by decide, by decide⟩, ⟨781481, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨783197, by norm_num, by decide, by decide⟩, ⟨783227, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨784981, by norm_num, by decide, by decide⟩, ⟨785003, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨786763, by norm_num, by decide, by decide⟩, ⟨786803, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨788537, by norm_num, by decide, by decide⟩, ⟨788549, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨790291, by norm_num, by decide, by decide⟩, ⟨790327, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨792073, by norm_num, by decide, by decide⟩, ⟨792101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨793867, by norm_num, by decide, by decide⟩, ⟨793889, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨795661, by norm_num, by decide, by decide⟩, ⟨795667, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨797429, by norm_num, by decide, by decide⟩, ⟨797473, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨799223, by norm_num, by decide, by decide⟩, ⟨799259, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨801019, by norm_num, by decide, by decide⟩, ⟨801037, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨802811, by norm_num, by decide, by decide⟩, ⟨802829, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨804607, by norm_num, by decide, by decide⟩, ⟨804611, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨806389, by norm_num, by decide, by decide⟩, ⟨806447, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨808187, by norm_num, by decide, by decide⟩, ⟨808211, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨809993, by norm_num, by decide, by decide⟩, ⟨810013, by norm_num, by decide, by decide⟩⟩

private theorem covered_901_925 (n : ℕ) (hLower : 901 ≤ n)
    (hUpper : n ≤ 925) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨811799, by norm_num, by decide, by decide⟩, ⟨811819, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨813601, by norm_num, by decide, by decide⟩, ⟨813613, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨815401, by norm_num, by decide, by decide⟩, ⟨815411, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨817211, by norm_num, by decide, by decide⟩, ⟨817237, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨819017, by norm_num, by decide, by decide⟩, ⟨819029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨820793, by norm_num, by decide, by decide⟩, ⟨820837, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨822631, by norm_num, by decide, by decide⟩, ⟨822667, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨824459, by norm_num, by decide, by decide⟩, ⟨824477, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨826271, by norm_num, by decide, by decide⟩, ⟨826283, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨828071, by norm_num, by decide, by decide⟩, ⟨828101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨829883, by norm_num, by decide, by decide⟩, ⟨829949, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨831739, by norm_num, by decide, by decide⟩, ⟨831751, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨833563, by norm_num, by decide, by decide⟩, ⟨833593, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨835391, by norm_num, by decide, by decide⟩, ⟨835399, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨837203, by norm_num, by decide, by decide⟩, ⟨837257, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨839051, by norm_num, by decide, by decide⟩, ⟨839071, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨840863, by norm_num, by decide, by decide⟩, ⟨840907, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨842701, by norm_num, by decide, by decide⟩, ⟨842729, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨844553, by norm_num, by decide, by decide⟩, ⟨844601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨846397, by norm_num, by decide, by decide⟩, ⟨846401, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨848227, by norm_num, by decide, by decide⟩, ⟨848251, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨850081, by norm_num, by decide, by decide⟩, ⟨850093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨851899, by norm_num, by decide, by decide⟩, ⟨851953, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨853763, by norm_num, by decide, by decide⟩, ⟨853793, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨855619, by norm_num, by decide, by decide⟩, ⟨855641, by norm_num, by decide, by decide⟩⟩

private theorem covered_926_950 (n : ℕ) (hLower : 926 ≤ n)
    (hUpper : n ≤ 950) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨857471, by norm_num, by decide, by decide⟩, ⟨857513, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨859321, by norm_num, by decide, by decide⟩, ⟨859361, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨861167, by norm_num, by decide, by decide⟩, ⟨861191, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨863017, by norm_num, by decide, by decide⟩, ⟨863047, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨864887, by norm_num, by decide, by decide⟩, ⟨864901, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨866759, by norm_num, by decide, by decide⟩, ⟨866777, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨868613, by norm_num, by decide, by decide⟩, ⟨868639, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨870479, by norm_num, by decide, by decide⟩, ⟨870491, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨872353, by norm_num, by decide, by decide⟩, ⟨872369, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨874217, by norm_num, by decide, by decide⟩, ⟨874229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨876079, by norm_num, by decide, by decide⟩, ⟨876097, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨877949, by norm_num, by decide, by decide⟩, ⟨877997, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨879839, by norm_num, by decide, by decide⟩, ⟨879859, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨881711, by norm_num, by decide, by decide⟩, ⟨881729, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨883579, by norm_num, by decide, by decide⟩, ⟨883613, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨885473, by norm_num, by decide, by decide⟩, ⟨885487, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨887333, by norm_num, by decide, by decide⟩, ⟨887377, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨889247, by norm_num, by decide, by decide⟩, ⟨889261, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨891133, by norm_num, by decide, by decide⟩, ⟨891151, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨893023, by norm_num, by decide, by decide⟩, ⟨893029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨894893, by norm_num, by decide, by decide⟩, ⟨894917, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨896803, by norm_num, by decide, by decide⟩, ⟨896837, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨898691, by norm_num, by decide, by decide⟩, ⟨898717, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨900593, by norm_num, by decide, by decide⟩, ⟨900607, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨902483, by norm_num, by decide, by decide⟩, ⟨902501, by norm_num, by decide, by decide⟩⟩

private theorem covered_951_975 (n : ℕ) (hLower : 951 ≤ n)
    (hUpper : n ≤ 975) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨904399, by norm_num, by decide, by decide⟩, ⟨904441, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨906293, by norm_num, by decide, by decide⟩, ⟨906313, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨908197, by norm_num, by decide, by decide⟩, ⟨908213, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨910109, by norm_num, by decide, by decide⟩, ⟨910121, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨912007, by norm_num, by decide, by decide⟩, ⟨912031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨913933, by norm_num, by decide, by decide⟩, ⟨913943, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨915839, by norm_num, by decide, by decide⟩, ⟨915851, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨917759, by norm_num, by decide, by decide⟩, ⟨917767, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨919679, by norm_num, by decide, by decide⟩, ⟨919691, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨921589, by norm_num, by decide, by decide⟩, ⟨921601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨923513, by norm_num, by decide, by decide⟩, ⟨923539, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨925423, by norm_num, by decide, by decide⟩, ⟨925447, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨927361, by norm_num, by decide, by decide⟩, ⟨927373, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨929293, by norm_num, by decide, by decide⟩, ⟨929303, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨931213, by norm_num, by decide, by decide⟩, ⟨931237, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨933151, by norm_num, by decide, by decide⟩, ⟨933157, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨935071, by norm_num, by decide, by decide⟩, ⟨935093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨937009, by norm_num, by decide, by decide⟩, ⟨937031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨938953, by norm_num, by decide, by decide⟩, ⟨938963, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨940889, by norm_num, by decide, by decide⟩, ⟨940903, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨942827, by norm_num, by decide, by decide⟩, ⟨942847, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨944777, by norm_num, by decide, by decide⟩, ⟨944803, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨946727, by norm_num, by decide, by decide⟩, ⟨946733, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨948671, by norm_num, by decide, by decide⟩, ⟨948707, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨950617, by norm_num, by decide, by decide⟩, ⟨950633, by norm_num, by decide, by decide⟩⟩

private theorem covered_976_1000 (n : ℕ) (hLower : 976 ≤ n)
    (hUpper : n ≤ 1000) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨952573, by norm_num, by decide, by decide⟩, ⟨952583, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨954517, by norm_num, by decide, by decide⟩, ⟨954539, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨956477, by norm_num, by decide, by decide⟩, ⟨956503, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨958439, by norm_num, by decide, by decide⟩, ⟨958459, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨960389, by norm_num, by decide, by decide⟩, ⟨960419, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨962341, by norm_num, by decide, by decide⟩, ⟨962363, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨964309, by norm_num, by decide, by decide⟩, ⟨964333, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨966271, by norm_num, by decide, by decide⟩, ⟨966293, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨968251, by norm_num, by decide, by decide⟩, ⟨968263, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨970219, by norm_num, by decide, by decide⟩, ⟨970231, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨972163, by norm_num, by decide, by decide⟩, ⟨972197, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨974167, by norm_num, by decide, by decide⟩, ⟨974177, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨976127, by norm_num, by decide, by decide⟩, ⟨976147, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨978113, by norm_num, by decide, by decide⟩, ⟨978149, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨980081, by norm_num, by decide, by decide⟩, ⟨980107, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨982067, by norm_num, by decide, by decide⟩, ⟨982087, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨984059, by norm_num, by decide, by decide⟩, ⟨984083, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨986047, by norm_num, by decide, by decide⟩, ⟨986053, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨988033, by norm_num, by decide, by decide⟩, ⟨988051, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨990023, by norm_num, by decide, by decide⟩, ⟨990037, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨992011, by norm_num, by decide, by decide⟩, ⟨992021, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨993997, by norm_num, by decide, by decide⟩, ⟨994013, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨996001, by norm_num, by decide, by decide⟩, ⟨996011, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨997991, by norm_num, by decide, by decide⟩, ⟨998009, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨999983, by norm_num, by decide, by decide⟩, ⟨1000003, by norm_num, by decide, by decide⟩⟩

private theorem covered_1001_1025 (n : ℕ) (hLower : 1001 ≤ n)
    (hUpper : n ≤ 1025) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1001989, by norm_num, by decide, by decide⟩, ⟨1002017, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1003963, by norm_num, by decide, by decide⟩, ⟨1004027, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1006007, by norm_num, by decide, by decide⟩, ⟨1006021, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1008013, by norm_num, by decide, by decide⟩, ⟨1008017, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1010003, by norm_num, by decide, by decide⟩, ⟨1010033, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1012031, by norm_num, by decide, by decide⟩, ⟨1012043, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1014037, by norm_num, by decide, by decide⟩, ⟨1014061, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1016053, by norm_num, by decide, by decide⟩, ⟨1016069, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1018057, by norm_num, by decide, by decide⟩, ⟨1018091, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1020079, by norm_num, by decide, by decide⟩, ⟨1020101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1022113, by norm_num, by decide, by decide⟩, ⟨1022123, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1024103, by norm_num, by decide, by decide⟩, ⟨1024151, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1026167, by norm_num, by decide, by decide⟩, ⟨1026197, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1028191, by norm_num, by decide, by decide⟩, ⟨1028201, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1030219, by norm_num, by decide, by decide⟩, ⟨1030241, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1032233, by norm_num, by decide, by decide⟩, ⟨1032259, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1034281, by norm_num, by decide, by decide⟩, ⟨1034309, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1036319, by norm_num, by decide, by decide⟩, ⟨1036327, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1038337, by norm_num, by decide, by decide⟩, ⟨1038383, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1040387, by norm_num, by decide, by decide⟩, ⟨1040407, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1042439, by norm_num, by decide, by decide⟩, ⟨1042451, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1044479, by norm_num, by decide, by decide⟩, ⟨1044509, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1046527, by norm_num, by decide, by decide⟩, ⟨1046557, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1048573, by norm_num, by decide, by decide⟩, ⟨1048583, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1050611, by norm_num, by decide, by decide⟩, ⟨1050631, by norm_num, by decide, by decide⟩⟩

private theorem covered_1026_1050 (n : ℕ) (hLower : 1026 ≤ n)
    (hUpper : n ≤ 1050) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1052663, by norm_num, by decide, by decide⟩, ⟨1052693, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1054723, by norm_num, by decide, by decide⟩, ⟨1054733, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1056779, by norm_num, by decide, by decide⟩, ⟨1056793, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1058839, by norm_num, by decide, by decide⟩, ⟨1058861, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1060883, by norm_num, by decide, by decide⟩, ⟨1060937, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1062949, by norm_num, by decide, by decide⟩, ⟨1062977, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1065019, by norm_num, by decide, by decide⟩, ⟨1065037, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1067083, by norm_num, by decide, by decide⟩, ⟨1067137, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1069141, by norm_num, by decide, by decide⟩, ⟨1069171, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1071223, by norm_num, by decide, by decide⟩, ⟨1071227, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1073279, by norm_num, by decide, by decide⟩, ⟨1073297, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1075357, by norm_num, by decide, by decide⟩, ⟨1075391, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1077421, by norm_num, by decide, by decide⟩, ⟨1077449, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1079509, by norm_num, by decide, by decide⟩, ⟨1079527, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1081583, by norm_num, by decide, by decide⟩, ⟨1081631, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1083659, by norm_num, by decide, by decide⟩, ⟨1083689, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1085753, by norm_num, by decide, by decide⟩, ⟨1085767, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1087843, by norm_num, by decide, by decide⟩, ⟨1087861, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1089919, by norm_num, by decide, by decide⟩, ⟨1089941, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1092023, by norm_num, by decide, by decide⟩, ⟨1092041, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1094101, by norm_num, by decide, by decide⟩, ⟨1094123, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1096201, by norm_num, by decide, by decide⟩, ⟨1096219, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1098301, by norm_num, by decide, by decide⟩, ⟨1098311, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1100387, by norm_num, by decide, by decide⟩, ⟨1100419, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1102483, by norm_num, by decide, by decide⟩, ⟨1102523, by norm_num, by decide, by decide⟩⟩

private theorem covered_851_1050 (n : ℕ) (hLower : 851 ≤ n)
    (hUpper : n ≤ 1050) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  by_cases hCut875 : n ≤ 875
  · exact covered_851_875 n (by omega) hCut875
  by_cases hCut900 : n ≤ 900
  · exact covered_876_900 n (by omega) hCut900
  by_cases hCut925 : n ≤ 925
  · exact covered_901_925 n (by omega) hCut925
  by_cases hCut950 : n ≤ 950
  · exact covered_926_950 n (by omega) hCut950
  by_cases hCut975 : n ≤ 975
  · exact covered_951_975 n (by omega) hCut975
  by_cases hCut1000 : n ≤ 1000
  · exact covered_976_1000 n (by omega) hCut1000
  by_cases hCut1025 : n ≤ 1025
  · exact covered_1001_1025 n (by omega) hCut1025
  exact covered_1026_1050 n (by omega) hUpper

private theorem covered_1051_1075 (n : ℕ) (hLower : 1051 ≤ n)
    (hUpper : n ≤ 1075) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1104599, by norm_num, by decide, by decide⟩, ⟨1104613, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1106689, by norm_num, by decide, by decide⟩, ⟨1106741, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1108801, by norm_num, by decide, by decide⟩, ⟨1108817, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1110913, by norm_num, by decide, by decide⟩, ⟨1110917, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1113019, by norm_num, by decide, by decide⟩, ⟨1113029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1115131, by norm_num, by decide, by decide⟩, ⟨1115189, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1117247, by norm_num, by decide, by decide⟩, ⟨1117253, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1119359, by norm_num, by decide, by decide⟩, ⟨1119389, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1121453, by norm_num, by decide, by decide⟩, ⟨1121509, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1123597, by norm_num, by decide, by decide⟩, ⟨1123601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1125713, by norm_num, by decide, by decide⟩, ⟨1125739, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1127837, by norm_num, by decide, by decide⟩, ⟨1127849, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1129963, by norm_num, by decide, by decide⟩, ⟨1129991, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1132091, by norm_num, by decide, by decide⟩, ⟨1132123, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1134193, by norm_num, by decide, by decide⟩, ⟨1134239, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1136339, by norm_num, by decide, by decide⟩, ⟨1136357, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1138483, by norm_num, by decide, by decide⟩, ⟨1138519, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1140619, by norm_num, by decide, by decide⟩, ⟨1140637, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1142759, by norm_num, by decide, by decide⟩, ⟨1142773, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1144889, by norm_num, by decide, by decide⟩, ⟨1144901, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1147039, by norm_num, by decide, by decide⟩, ⟨1147043, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1149167, by norm_num, by decide, by decide⟩, ⟨1149191, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1151327, by norm_num, by decide, by decide⟩, ⟨1151333, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1153463, by norm_num, by decide, by decide⟩, ⟨1153483, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1155619, by norm_num, by decide, by decide⟩, ⟨1155629, by norm_num, by decide, by decide⟩⟩

private theorem covered_1076_1100 (n : ℕ) (hLower : 1076 ≤ n)
    (hUpper : n ≤ 1100) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1157773, by norm_num, by decide, by decide⟩, ⟨1157791, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1159919, by norm_num, by decide, by decide⟩, ⟨1159967, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1162081, by norm_num, by decide, by decide⟩, ⟨1162093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1164221, by norm_num, by decide, by decide⟩, ⟨1164253, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1166393, by norm_num, by decide, by decide⟩, ⟨1166401, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1168553, by norm_num, by decide, by decide⟩, ⟨1168619, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1170721, by norm_num, by decide, by decide⟩, ⟨1170727, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1172867, by norm_num, by decide, by decide⟩, ⟨1172893, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1175039, by norm_num, by decide, by decide⟩, ⟨1175071, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1177223, by norm_num, by decide, by decide⟩, ⟨1177237, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1179389, by norm_num, by decide, by decide⟩, ⟨1179403, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1181563, by norm_num, by decide, by decide⟩, ⟨1181573, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1183739, by norm_num, by decide, by decide⟩, ⟨1183753, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1185907, by norm_num, by decide, by decide⟩, ⟨1185929, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1188073, by norm_num, by decide, by decide⟩, ⟨1188149, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1190279, by norm_num, by decide, by decide⟩, ⟨1190291, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1192453, by norm_num, by decide, by decide⟩, ⟨1192469, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1194631, by norm_num, by decide, by decide⟩, ⟨1194659, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1196813, by norm_num, by decide, by decide⟩, ⟨1196837, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1198999, by norm_num, by decide, by decide⟩, ⟨1199039, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1201201, by norm_num, by decide, by decide⟩, ⟨1201217, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1203361, by norm_num, by decide, by decide⟩, ⟨1203421, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1205563, by norm_num, by decide, by decide⟩, ⟨1205609, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1207769, by norm_num, by decide, by decide⟩, ⟨1207841, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1209979, by norm_num, by decide, by decide⟩, ⟨1210003, by norm_num, by decide, by decide⟩⟩

private theorem covered_1101_1125 (n : ℕ) (hLower : 1101 ≤ n)
    (hUpper : n ≤ 1125) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1212199, by norm_num, by decide, by decide⟩, ⟨1212221, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1214401, by norm_num, by decide, by decide⟩, ⟨1214407, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1216603, by norm_num, by decide, by decide⟩, ⟨1216619, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1218787, by norm_num, by decide, by decide⟩, ⟨1218821, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1221019, by norm_num, by decide, by decide⟩, ⟨1221029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1223231, by norm_num, by decide, by decide⟩, ⟨1223237, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1225409, by norm_num, by decide, by decide⟩, ⟨1225459, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1227659, by norm_num, by decide, by decide⟩, ⟨1227683, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1229873, by norm_num, by decide, by decide⟩, ⟨1229897, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1232089, by norm_num, by decide, by decide⟩, ⟨1232171, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1234309, by norm_num, by decide, by decide⟩, ⟨1234333, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1236541, by norm_num, by decide, by decide⟩, ⟨1236553, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1238767, by norm_num, by decide, by decide⟩, ⟨1238771, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1240991, by norm_num, by decide, by decide⟩, ⟨1240999, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1243211, by norm_num, by decide, by decide⟩, ⟨1243271, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1245451, by norm_num, by decide, by decide⟩, ⟨1245479, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1247663, by norm_num, by decide, by decide⟩, ⟨1247693, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1249921, by norm_num, by decide, by decide⟩, ⟨1249939, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1252159, by norm_num, by decide, by decide⟩, ⟨1252177, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1254377, by norm_num, by decide, by decide⟩, ⟨1254427, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1256621, by norm_num, by decide, by decide⟩, ⟨1256659, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1258877, by norm_num, by decide, by decide⟩, ⟨1258889, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1261121, by norm_num, by decide, by decide⟩, ⟨1261133, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1263373, by norm_num, by decide, by decide⟩, ⟨1263377, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1265623, by norm_num, by decide, by decide⟩, ⟨1265639, by norm_num, by decide, by decide⟩⟩

private theorem covered_1126_1150 (n : ℕ) (hLower : 1126 ≤ n)
    (hUpper : n ≤ 1150) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1267873, by norm_num, by decide, by decide⟩, ⟨1267883, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1270123, by norm_num, by decide, by decide⟩, ⟨1270141, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1272379, by norm_num, by decide, by decide⟩, ⟨1272409, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1274633, by norm_num, by decide, by decide⟩, ⟨1274671, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1276897, by norm_num, by decide, by decide⟩, ⟨1276903, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1279141, by norm_num, by decide, by decide⟩, ⟨1279163, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1281407, by norm_num, by decide, by decide⟩, ⟨1281431, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1283683, by norm_num, by decide, by decide⟩, ⟨1283701, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1285943, by norm_num, by decide, by decide⟩, ⟨1285969, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1288213, by norm_num, by decide, by decide⟩, ⟨1288247, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1290491, by norm_num, by decide, by decide⟩, ⟨1290503, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1292737, by norm_num, by decide, by decide⟩, ⟨1292783, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1295033, by norm_num, by decide, by decide⟩, ⟨1295051, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1297313, by norm_num, by decide, by decide⟩, ⟨1297333, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1299583, by norm_num, by decide, by decide⟩, ⟨1299601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1301879, by norm_num, by decide, by decide⟩, ⟨1301887, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1304137, by norm_num, by decide, by decide⟩, ⟨1304167, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1306447, by norm_num, by decide, by decide⟩, ⟨1306451, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1308731, by norm_num, by decide, by decide⟩, ⟨1308737, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1311001, by norm_num, by decide, by decide⟩, ⟨1311029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1313311, by norm_num, by decide, by decide⟩, ⟨1313317, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1315607, by norm_num, by decide, by decide⟩, ⟨1315621, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1317887, by norm_num, by decide, by decide⟩, ⟨1317917, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1320199, by norm_num, by decide, by decide⟩, ⟨1320211, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1322483, by norm_num, by decide, by decide⟩, ⟨1322501, by norm_num, by decide, by decide⟩⟩

private theorem covered_1151_1175 (n : ℕ) (hLower : 1151 ≤ n)
    (hUpper : n ≤ 1175) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1324783, by norm_num, by decide, by decide⟩, ⟨1324819, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1327099, by norm_num, by decide, by decide⟩, ⟨1327111, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1329407, by norm_num, by decide, by decide⟩, ⟨1329437, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1331711, by norm_num, by decide, by decide⟩, ⟨1331719, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1333999, by norm_num, by decide, by decide⟩, ⟨1334057, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1336333, by norm_num, by decide, by decide⟩, ⟨1336337, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1338647, by norm_num, by decide, by decide⟩, ⟨1338653, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1340959, by norm_num, by decide, by decide⟩, ⟨1340981, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1343263, by norm_num, by decide, by decide⟩, ⟨1343299, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1345583, by norm_num, by decide, by decide⟩, ⟨1345621, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1347919, by norm_num, by decide, by decide⟩, ⟨1347937, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1350229, by norm_num, by decide, by decide⟩, ⟨1350247, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1352557, by norm_num, by decide, by decide⟩, ⟨1352597, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1354889, by norm_num, by decide, by decide⟩, ⟨1354901, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1357201, by norm_num, by decide, by decide⟩, ⟨1357333, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1359529, by norm_num, by decide, by decide⟩, ⟨1359563, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1361879, by norm_num, by decide, by decide⟩, ⟨1361903, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1364221, by norm_num, by decide, by decide⟩, ⟨1364239, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1366549, by norm_num, by decide, by decide⟩, ⟨1366577, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1368869, by norm_num, by decide, by decide⟩, ⟨1368907, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1371229, by norm_num, by decide, by decide⟩, ⟨1371259, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1373563, by norm_num, by decide, by decide⟩, ⟨1373591, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1375921, by norm_num, by decide, by decide⟩, ⟨1375937, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1378271, by norm_num, by decide, by decide⟩, ⟨1378277, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1380623, by norm_num, by decide, by decide⟩, ⟨1380629, by norm_num, by decide, by decide⟩⟩

private theorem covered_1176_1200 (n : ℕ) (hLower : 1176 ≤ n)
    (hUpper : n ≤ 1200) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1382959, by norm_num, by decide, by decide⟩, ⟨1382977, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1385327, by norm_num, by decide, by decide⟩, ⟨1385333, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1387681, by norm_num, by decide, by decide⟩, ⟨1387691, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1390027, by norm_num, by decide, by decide⟩, ⟨1390043, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1392379, by norm_num, by decide, by decide⟩, ⟨1392407, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1394753, by norm_num, by decide, by decide⟩, ⟨1394777, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1397119, by norm_num, by decide, by decide⟩, ⟨1397131, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1399477, by norm_num, by decide, by decide⟩, ⟨1399493, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1401823, by norm_num, by decide, by decide⟩, ⟨1401857, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1404211, by norm_num, by decide, by decide⟩, ⟨1404229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1406593, by norm_num, by decide, by decide⟩, ⟨1406609, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1408963, by norm_num, by decide, by decide⟩, ⟨1408987, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1411331, by norm_num, by decide, by decide⟩, ⟨1411369, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1413691, by norm_num, by decide, by decide⟩, ⟨1413749, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1416097, by norm_num, by decide, by decide⟩, ⟨1416109, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1418453, by norm_num, by decide, by decide⟩, ⟨1418491, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1420847, by norm_num, by decide, by decide⟩, ⟨1420879, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1423243, by norm_num, by decide, by decide⟩, ⟨1423259, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1425629, by norm_num, by decide, by decide⟩, ⟨1425649, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1428013, by norm_num, by decide, by decide⟩, ⟨1428029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1430413, by norm_num, by decide, by decide⟩, ⟨1430419, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1432807, by norm_num, by decide, by decide⟩, ⟨1432813, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1435201, by norm_num, by decide, by decide⟩, ⟨1435219, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1437581, by norm_num, by decide, by decide⟩, ⟨1437607, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1439989, by norm_num, by decide, by decide⟩, ⟨1440011, by norm_num, by decide, by decide⟩⟩

private theorem covered_1201_1225 (n : ℕ) (hLower : 1201 ≤ n)
    (hUpper : n ≤ 1225) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1442393, by norm_num, by decide, by decide⟩, ⟨1442411, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1444801, by norm_num, by decide, by decide⟩, ⟨1444811, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1447189, by norm_num, by decide, by decide⟩, ⟨1447213, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1449611, by norm_num, by decide, by decide⟩, ⟨1449619, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1451969, by norm_num, by decide, by decide⟩, ⟨1452047, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1454419, by norm_num, by decide, by decide⟩, ⟨1454441, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1456837, by norm_num, by decide, by decide⟩, ⟨1456867, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1459261, by norm_num, by decide, by decide⟩, ⟨1459277, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1461671, by norm_num, by decide, by decide⟩, ⟨1461683, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1464079, by norm_num, by decide, by decide⟩, ⟨1464101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1466519, by norm_num, by decide, by decide⟩, ⟨1466533, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1468939, by norm_num, by decide, by decide⟩, ⟨1468949, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1471361, by norm_num, by decide, by decide⟩, ⟨1471397, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1473793, by norm_num, by decide, by decide⟩, ⟨1473803, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1476217, by norm_num, by decide, by decide⟩, ⟨1476227, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1478639, by norm_num, by decide, by decide⟩, ⟨1478663, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1481071, by norm_num, by decide, by decide⟩, ⟨1481099, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1483519, by norm_num, by decide, by decide⟩, ⟨1483529, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1485947, by norm_num, by decide, by decide⟩, ⟨1486003, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1488379, by norm_num, by decide, by decide⟩, ⟨1488413, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1490833, by norm_num, by decide, by decide⟩, ⟨1490843, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1493281, by norm_num, by decide, by decide⟩, ⟨1493291, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1495727, by norm_num, by decide, by decide⟩, ⟨1495751, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1498153, by norm_num, by decide, by decide⟩, ⟨1498213, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1500619, by norm_num, by decide, by decide⟩, ⟨1500643, by norm_num, by decide, by decide⟩⟩

private theorem covered_1226_1250 (n : ℕ) (hLower : 1226 ≤ n)
    (hUpper : n ≤ 1250) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1503059, by norm_num, by decide, by decide⟩, ⟨1503091, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1505521, by norm_num, by decide, by decide⟩, ⟨1505563, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1507921, by norm_num, by decide, by decide⟩, ⟨1507993, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1510429, by norm_num, by decide, by decide⟩, ⟨1510469, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1512877, by norm_num, by decide, by decide⟩, ⟨1512923, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1515359, by norm_num, by decide, by decide⟩, ⟨1515377, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1517819, by norm_num, by decide, by decide⟩, ⟨1517837, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1520287, by norm_num, by decide, by decide⟩, ⟨1520291, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1522733, by norm_num, by decide, by decide⟩, ⟨1522769, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1525219, by norm_num, by decide, by decide⟩, ⟨1525229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1527689, by norm_num, by decide, by decide⟩, ⟨1527703, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1530157, by norm_num, by decide, by decide⟩, ⟨1530173, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1532639, by norm_num, by decide, by decide⟩, ⟨1532647, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1535119, by norm_num, by decide, by decide⟩, ⟨1535123, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1537561, by norm_num, by decide, by decide⟩, ⟨1537607, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1540079, by norm_num, by decide, by decide⟩, ⟨1540087, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1542551, by norm_num, by decide, by decide⟩, ⟨1542571, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1545043, by norm_num, by decide, by decide⟩, ⟨1545059, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1547521, by norm_num, by decide, by decide⟩, ⟨1547537, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1549997, by norm_num, by decide, by decide⟩, ⟨1550027, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1552513, by norm_num, by decide, by decide⟩, ⟨1552517, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1554989, by norm_num, by decide, by decide⟩, ⟨1555013, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1557499, by norm_num, by decide, by decide⟩, ⟨1557509, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1559989, by norm_num, by decide, by decide⟩, ⟨1560007, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1562471, by norm_num, by decide, by decide⟩, ⟨1562513, by norm_num, by decide, by decide⟩⟩

private theorem covered_1051_1250 (n : ℕ) (hLower : 1051 ≤ n)
    (hUpper : n ≤ 1250) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  by_cases hCut1075 : n ≤ 1075
  · exact covered_1051_1075 n (by omega) hCut1075
  by_cases hCut1100 : n ≤ 1100
  · exact covered_1076_1100 n (by omega) hCut1100
  by_cases hCut1125 : n ≤ 1125
  · exact covered_1101_1125 n (by omega) hCut1125
  by_cases hCut1150 : n ≤ 1150
  · exact covered_1126_1150 n (by omega) hCut1150
  by_cases hCut1175 : n ≤ 1175
  · exact covered_1151_1175 n (by omega) hCut1175
  by_cases hCut1200 : n ≤ 1200
  · exact covered_1176_1200 n (by omega) hCut1200
  by_cases hCut1225 : n ≤ 1225
  · exact covered_1201_1225 n (by omega) hCut1225
  exact covered_1226_1250 n (by omega) hUpper

private theorem covered_1251_1275 (n : ℕ) (hLower : 1251 ≤ n)
    (hUpper : n ≤ 1275) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1564999, by norm_num, by decide, by decide⟩, ⟨1565009, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1567499, by norm_num, by decide, by decide⟩, ⟨1567513, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1570007, by norm_num, by decide, by decide⟩, ⟨1570043, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1572511, by norm_num, by decide, by decide⟩, ⟨1572521, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1575011, by norm_num, by decide, by decide⟩, ⟨1575029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1577533, by norm_num, by decide, by decide⟩, ⟨1577539, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1580041, by norm_num, by decide, by decide⟩, ⟨1580053, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1582549, by norm_num, by decide, by decide⟩, ⟨1582573, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1585033, by norm_num, by decide, by decide⟩, ⟨1585093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1587587, by norm_num, by decide, by decide⟩, ⟨1587611, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1590119, by norm_num, by decide, by decide⟩, ⟨1590131, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1592639, by norm_num, by decide, by decide⟩, ⟨1592653, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1595149, by norm_num, by decide, by decide⟩, ⟨1595173, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1597693, by norm_num, by decide, by decide⟩, ⟨1597699, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1600223, by norm_num, by decide, by decide⟩, ⟨1600241, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1602751, by norm_num, by decide, by decide⟩, ⟨1602761, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1605287, by norm_num, by decide, by decide⟩, ⟨1605299, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1607821, by norm_num, by decide, by decide⟩, ⟨1607831, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1610353, by norm_num, by decide, by decide⟩, ⟨1610369, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1612859, by norm_num, by decide, by decide⟩, ⟨1612903, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1615433, by norm_num, by decide, by decide⟩, ⟨1615447, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1617977, by norm_num, by decide, by decide⟩, ⟨1617989, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1620523, by norm_num, by decide, by decide⟩, ⟨1620539, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1623071, by norm_num, by decide, by decide⟩, ⟨1623077, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1625587, by norm_num, by decide, by decide⟩, ⟨1625629, by norm_num, by decide, by decide⟩⟩

private theorem covered_1276_1300 (n : ℕ) (hLower : 1276 ≤ n)
    (hUpper : n ≤ 1300) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1628173, by norm_num, by decide, by decide⟩, ⟨1628177, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1630721, by norm_num, by decide, by decide⟩, ⟨1630763, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1633277, by norm_num, by decide, by decide⟩, ⟨1633319, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1635827, by norm_num, by decide, by decide⟩, ⟨1635863, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1638353, by norm_num, by decide, by decide⟩, ⟨1638431, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1640953, by norm_num, by decide, by decide⟩, ⟨1640971, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1643513, by norm_num, by decide, by decide⟩, ⟨1643539, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1646033, by norm_num, by decide, by decide⟩, ⟨1646101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1648613, by norm_num, by decide, by decide⟩, ⟨1648697, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1651219, by norm_num, by decide, by decide⟩, ⟨1651229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1653791, by norm_num, by decide, by decide⟩, ⟨1653853, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1656367, by norm_num, by decide, by decide⟩, ⟨1656383, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1658941, by norm_num, by decide, by decide⟩, ⟨1658957, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1661519, by norm_num, by decide, by decide⟩, ⟨1661549, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1664083, by norm_num, by decide, by decide⟩, ⟨1664101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1666657, by norm_num, by decide, by decide⟩, ⟨1666711, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1669259, by norm_num, by decide, by decide⟩, ⟨1669279, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1671781, by norm_num, by decide, by decide⟩, ⟨1671907, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1674433, by norm_num, by decide, by decide⟩, ⟨1674437, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1677019, by norm_num, by decide, by decide⟩, ⟨1677031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1679609, by norm_num, by decide, by decide⟩, ⟨1679627, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1682207, by norm_num, by decide, by decide⟩, ⟨1682237, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1684801, by norm_num, by decide, by decide⟩, ⟨1684829, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1687393, by norm_num, by decide, by decide⟩, ⟨1687421, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1689967, by norm_num, by decide, by decide⟩, ⟨1690009, by norm_num, by decide, by decide⟩⟩

private theorem covered_1301_1325 (n : ℕ) (hLower : 1301 ≤ n)
    (hUpper : n ≤ 1325) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1692589, by norm_num, by decide, by decide⟩, ⟨1692629, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1695191, by norm_num, by decide, by decide⟩, ⟨1695209, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1697803, by norm_num, by decide, by decide⟩, ⟨1697827, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1700383, by norm_num, by decide, by decide⟩, ⟨1700423, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1702993, by norm_num, by decide, by decide⟩, ⟨1703041, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1705601, by norm_num, by decide, by decide⟩, ⟨1705637, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1708247, by norm_num, by decide, by decide⟩, ⟨1708283, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1710857, by norm_num, by decide, by decide⟩, ⟨1710869, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1713469, by norm_num, by decide, by decide⟩, ⟨1713493, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1716089, by norm_num, by decide, by decide⟩, ⟨1716103, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1718719, by norm_num, by decide, by decide⟩, ⟨1718723, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1721339, by norm_num, by decide, by decide⟩, ⟨1721347, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1723961, by norm_num, by decide, by decide⟩, ⟨1723973, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1726591, by norm_num, by decide, by decide⟩, ⟨1726597, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1729207, by norm_num, by decide, by decide⟩, ⟨1729229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1731853, by norm_num, by decide, by decide⟩, ⟨1731857, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1734463, by norm_num, by decide, by decide⟩, ⟨1734497, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1737103, by norm_num, by decide, by decide⟩, ⟨1737161, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1739747, by norm_num, by decide, by decide⟩, ⟨1739767, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1742393, by norm_num, by decide, by decide⟩, ⟨1742401, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1745039, by norm_num, by decide, by decide⟩, ⟨1745057, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1747661, by norm_num, by decide, by decide⟩, ⟨1747699, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1750319, by norm_num, by decide, by decide⟩, ⟨1750351, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1752953, by norm_num, by decide, by decide⟩, ⟨1752977, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1755599, by norm_num, by decide, by decide⟩, ⟨1755629, by norm_num, by decide, by decide⟩⟩

private theorem covered_1326_1350 (n : ℕ) (hLower : 1326 ≤ n)
    (hUpper : n ≤ 1350) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1758269, by norm_num, by decide, by decide⟩, ⟨1758283, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1760923, by norm_num, by decide, by decide⟩, ⟨1760947, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1763579, by norm_num, by decide, by decide⟩, ⟨1763603, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1766231, by norm_num, by decide, by decide⟩, ⟨1766243, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1768873, by norm_num, by decide, by decide⟩, ⟨1768903, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1771559, by norm_num, by decide, by decide⟩, ⟨1771607, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1774217, by norm_num, by decide, by decide⟩, ⟨1774247, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1776881, by norm_num, by decide, by decide⟩, ⟨1776913, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1779541, by norm_num, by decide, by decide⟩, ⟨1779571, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1782211, by norm_num, by decide, by decide⟩, ⟨1782239, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1784891, by norm_num, by decide, by decide⟩, ⟨1784903, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1787561, by norm_num, by decide, by decide⟩, ⟨1787573, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1790233, by norm_num, by decide, by decide⟩, ⟨1790263, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1792913, by norm_num, by decide, by decide⟩, ⟨1792927, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1795583, by norm_num, by decide, by decide⟩, ⟨1795601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1798273, by norm_num, by decide, by decide⟩, ⟨1798289, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1800961, by norm_num, by decide, by decide⟩, ⟨1800973, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1803647, by norm_num, by decide, by decide⟩, ⟨1803667, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1806331, by norm_num, by decide, by decide⟩, ⟨1806341, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1808993, by norm_num, by decide, by decide⟩, ⟨1809029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1811683, by norm_num, by decide, by decide⟩, ⟨1811723, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1814383, by norm_num, by decide, by decide⟩, ⟨1814413, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1817099, by norm_num, by decide, by decide⟩, ⟨1817131, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1819781, by norm_num, by decide, by decide⟩, ⟨1819819, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1822493, by norm_num, by decide, by decide⟩, ⟨1822501, by norm_num, by decide, by decide⟩⟩

private theorem covered_1351_1375 (n : ℕ) (hLower : 1351 ≤ n)
    (hUpper : n ≤ 1375) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1825193, by norm_num, by decide, by decide⟩, ⟨1825207, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1827901, by norm_num, by decide, by decide⟩, ⟨1827929, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1830599, by norm_num, by decide, by decide⟩, ⟨1830613, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1833269, by norm_num, by decide, by decide⟩, ⟨1833317, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1836011, by norm_num, by decide, by decide⟩, ⟨1836031, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1838719, by norm_num, by decide, by decide⟩, ⟨1838741, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1841447, by norm_num, by decide, by decide⟩, ⟨1841473, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1844153, by norm_num, by decide, by decide⟩, ⟨1844179, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1846879, by norm_num, by decide, by decide⟩, ⟨1846903, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1849579, by norm_num, by decide, by decide⟩, ⟨1849609, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1852307, by norm_num, by decide, by decide⟩, ⟨1852327, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1855039, by norm_num, by decide, by decide⟩, ⟨1855093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1857767, by norm_num, by decide, by decide⟩, ⟨1857773, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1860479, by norm_num, by decide, by decide⟩, ⟨1860503, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1863223, by norm_num, by decide, by decide⟩, ⟨1863229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1865939, by norm_num, by decide, by decide⟩, ⟨1865957, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1868687, by norm_num, by decide, by decide⟩, ⟨1868693, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1871417, by norm_num, by decide, by decide⟩, ⟨1871437, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1874153, by norm_num, by decide, by decide⟩, ⟨1874177, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1876859, by norm_num, by decide, by decide⟩, ⟨1876949, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1879621, by norm_num, by decide, by decide⟩, ⟨1879643, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1882369, by norm_num, by decide, by decide⟩, ⟨1882403, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1885069, by norm_num, by decide, by decide⟩, ⟨1885151, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1887857, by norm_num, by decide, by decide⟩, ⟨1887877, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1890617, by norm_num, by decide, by decide⟩, ⟨1890631, by norm_num, by decide, by decide⟩⟩

private theorem covered_1376_1400 (n : ℕ) (hLower : 1376 ≤ n)
    (hUpper : n ≤ 1400) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1893373, by norm_num, by decide, by decide⟩, ⟨1893377, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1896109, by norm_num, by decide, by decide⟩, ⟨1896133, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1898881, by norm_num, by decide, by decide⟩, ⟨1898887, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1901639, by norm_num, by decide, by decide⟩, ⟨1901651, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1904311, by norm_num, by decide, by decide⟩, ⟨1904407, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1907153, by norm_num, by decide, by decide⟩, ⟨1907189, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1909909, by norm_num, by decide, by decide⟩, ⟨1909927, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1912681, by norm_num, by decide, by decide⟩, ⟨1912693, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1915451, by norm_num, by decide, by decide⟩, ⟨1915469, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1918219, by norm_num, by decide, by decide⟩, ⟨1918237, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1920991, by norm_num, by decide, by decide⟩, ⟨1921013, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1923763, by norm_num, by decide, by decide⟩, ⟨1923781, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1926541, by norm_num, by decide, by decide⟩, ⟨1926569, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1929311, by norm_num, by decide, by decide⟩, ⟨1929329, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1932089, by norm_num, by decide, by decide⟩, ⟨1932107, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1934879, by norm_num, by decide, by decide⟩, ⟨1934887, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1937659, by norm_num, by decide, by decide⟩, ⟨1937699, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1940447, by norm_num, by decide, by decide⟩, ⟨1940453, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1943231, by norm_num, by decide, by decide⟩, ⟨1943237, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1946017, by norm_num, by decide, by decide⟩, ⟨1946029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1948801, by norm_num, by decide, by decide⟩, ⟨1948847, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1951603, by norm_num, by decide, by decide⟩, ⟨1951627, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1954391, by norm_num, by decide, by decide⟩, ⟨1954411, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1957187, by norm_num, by decide, by decide⟩, ⟨1957243, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1959973, by norm_num, by decide, by decide⟩, ⟨1960009, by norm_num, by decide, by decide⟩⟩

private theorem covered_1401_1425 (n : ℕ) (hLower : 1401 ≤ n)
    (hUpper : n ≤ 1425) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨1962787, by norm_num, by decide, by decide⟩, ⟨1962809, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1965577, by norm_num, by decide, by decide⟩, ⟨1965619, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1968403, by norm_num, by decide, by decide⟩, ⟨1968427, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1971209, by norm_num, by decide, by decide⟩, ⟨1971241, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1973999, by norm_num, by decide, by decide⟩, ⟨1974029, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1976831, by norm_num, by decide, by decide⟩, ⟨1976837, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1979617, by norm_num, by decide, by decide⟩, ⟨1979683, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1982447, by norm_num, by decide, by decide⟩, ⟨1982467, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1985279, by norm_num, by decide, by decide⟩, ⟨1985287, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1988089, by norm_num, by decide, by decide⟩, ⟨1988101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1990907, by norm_num, by decide, by decide⟩, ⟨1990927, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1993729, by norm_num, by decide, by decide⟩, ⟨1993757, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1996559, by norm_num, by decide, by decide⟩, ⟨1996573, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨1999379, by norm_num, by decide, by decide⟩, ⟨1999423, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2002223, by norm_num, by decide, by decide⟩, ⟨2002229, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2005039, by norm_num, by decide, by decide⟩, ⟨2005057, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2007883, by norm_num, by decide, by decide⟩, ⟨2007899, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2010721, by norm_num, by decide, by decide⟩, ⟨2010727, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2013553, by norm_num, by decide, by decide⟩, ⟨2013589, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2016397, by norm_num, by decide, by decide⟩, ⟨2016401, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2019223, by norm_num, by decide, by decide⟩, ⟨2019257, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2022077, by norm_num, by decide, by decide⟩, ⟨2022101, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2024917, by norm_num, by decide, by decide⟩, ⟨2024933, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2027759, by norm_num, by decide, by decide⟩, ⟨2027783, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2030617, by norm_num, by decide, by decide⟩, ⟨2030627, by norm_num, by decide, by decide⟩⟩

private theorem covered_1426_1450 (n : ℕ) (hLower : 1426 ≤ n)
    (hUpper : n ≤ 1450) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨2033461, by norm_num, by decide, by decide⟩, ⟨2033497, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2036323, by norm_num, by decide, by decide⟩, ⟨2036339, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2039179, by norm_num, by decide, by decide⟩, ⟨2039197, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2042039, by norm_num, by decide, by decide⟩, ⟨2042059, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2044883, by norm_num, by decide, by decide⟩, ⟨2044901, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2047741, by norm_num, by decide, by decide⟩, ⟨2047781, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2050621, by norm_num, by decide, by decide⟩, ⟨2050639, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2053459, by norm_num, by decide, by decide⟩, ⟨2053507, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2056343, by norm_num, by decide, by decide⟩, ⟨2056357, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2059223, by norm_num, by decide, by decide⟩, ⟨2059231, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2062091, by norm_num, by decide, by decide⟩, ⟨2062129, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2064961, by norm_num, by decide, by decide⟩, ⟨2064971, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2067823, by norm_num, by decide, by decide⟩, ⟨2067851, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2070709, by norm_num, by decide, by decide⟩, ⟨2070737, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2073563, by norm_num, by decide, by decide⟩, ⟨2073601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2076469, by norm_num, by decide, by decide⟩, ⟨2076539, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2079353, by norm_num, by decide, by decide⟩, ⟨2079401, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2082247, by norm_num, by decide, by decide⟩, ⟨2082253, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2085133, by norm_num, by decide, by decide⟩, ⟨2085143, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2088013, by norm_num, by decide, by decide⟩, ⟨2088061, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2090873, by norm_num, by decide, by decide⟩, ⟨2090923, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2093807, by norm_num, by decide, by decide⟩, ⟨2093813, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2096693, by norm_num, by decide, by decide⟩, ⟨2096713, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2099593, by norm_num, by decide, by decide⟩, ⟨2099611, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2102497, by norm_num, by decide, by decide⟩, ⟨2102519, by norm_num, by decide, by decide⟩⟩

private theorem covered_1251_1450 (n : ℕ) (hLower : 1251 ≤ n)
    (hUpper : n ≤ 1450) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  by_cases hCut1275 : n ≤ 1275
  · exact covered_1251_1275 n (by omega) hCut1275
  by_cases hCut1300 : n ≤ 1300
  · exact covered_1276_1300 n (by omega) hCut1300
  by_cases hCut1325 : n ≤ 1325
  · exact covered_1301_1325 n (by omega) hCut1325
  by_cases hCut1350 : n ≤ 1350
  · exact covered_1326_1350 n (by omega) hCut1350
  by_cases hCut1375 : n ≤ 1375
  · exact covered_1351_1375 n (by omega) hCut1375
  by_cases hCut1400 : n ≤ 1400
  · exact covered_1376_1400 n (by omega) hCut1400
  by_cases hCut1425 : n ≤ 1425
  · exact covered_1401_1425 n (by omega) hCut1425
  exact covered_1426_1450 n (by omega) hUpper

private theorem covered_1451_1475 (n : ℕ) (hLower : 1451 ≤ n)
    (hUpper : n ≤ 1475) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨2105381, by norm_num, by decide, by decide⟩, ⟨2105407, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2108299, by norm_num, by decide, by decide⟩, ⟨2108317, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2111189, by norm_num, by decide, by decide⟩, ⟨2111231, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2114113, by norm_num, by decide, by decide⟩, ⟨2114141, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2116997, by norm_num, by decide, by decide⟩, ⟨2117039, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2119921, by norm_num, by decide, by decide⟩, ⟨2119937, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2122843, by norm_num, by decide, by decide⟩, ⟨2122853, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2125757, by norm_num, by decide, by decide⟩, ⟨2125771, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2128669, by norm_num, by decide, by decide⟩, ⟨2128697, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2131573, by norm_num, by decide, by decide⟩, ⟨2131601, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2134519, by norm_num, by decide, by decide⟩, ⟨2134529, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2137441, by norm_num, by decide, by decide⟩, ⟨2137451, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2140367, by norm_num, by decide, by decide⟩, ⟨2140387, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2143279, by norm_num, by decide, by decide⟩, ⟨2143313, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2146219, by norm_num, by decide, by decide⟩, ⟨2146231, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2149151, by norm_num, by decide, by decide⟩, ⟨2149171, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2152079, by norm_num, by decide, by decide⟩, ⟨2152093, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2155009, by norm_num, by decide, by decide⟩, ⟨2155057, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2157923, by norm_num, by decide, by decide⟩, ⟨2157989, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2160883, by norm_num, by decide, by decide⟩, ⟨2160913, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2163829, by norm_num, by decide, by decide⟩, ⟨2163851, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2166763, by norm_num, by decide, by decide⟩, ⟨2166797, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2169707, by norm_num, by decide, by decide⟩, ⟨2169749, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2172673, by norm_num, by decide, by decide⟩, ⟨2172679, by norm_num, by decide, by decide⟩⟩
  · exact ⟨⟨2175601, by norm_num, by decide, by decide⟩, ⟨2175629, by norm_num, by decide, by decide⟩⟩

private theorem covered_1476_1476 (n : ℕ) (hLower : 1476 ≤ n)
    (hUpper : n ≤ 1476) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  interval_cases n
  · exact ⟨⟨2178571, by norm_num, by decide, by decide⟩, ⟨2178581, by norm_num, by decide, by decide⟩⟩

private theorem covered_1451_1476 (n : ℕ) (hLower : 1451 ≤ n)
    (hUpper : n ≤ 1476) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  by_cases hCut1475 : n ≤ 1475
  · exact covered_1451_1475 n (by omega) hCut1475
  exact covered_1476_1476 n (by omega) hUpper

private theorem covered_451_1476 (n : ℕ) (hLower : 451 ≤ n)
    (hUpper : n ≤ 1476) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
    (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  by_cases hCut650 : n ≤ 650
  · exact covered_451_650 n (by omega) hCut650
  by_cases hCut850 : n ≤ 850
  · exact covered_651_850 n (by omega) hCut850
  by_cases hCut1050 : n ≤ 1050
  · exact covered_851_1050 n (by omega) hCut1050
  by_cases hCut1250 : n ≤ 1250
  · exact covered_1051_1250 n (by omega) hCut1250
  by_cases hCut1450 : n ≤ 1450
  · exact covered_1251_1450 n (by omega) hCut1450
  exact covered_1451_1476 n (by omega) hUpper


open Nat

/-- Consecutive primes that bracket the left endpoint of an open interval. -/
private theorem exists_prime_bracket {a : ℕ} (ha : 2 ≤ a) :
    ∃ i : ℕ, nth Nat.Prime i ≤ a ∧ a < nth Nat.Prime (i + 1) := by
  let k := primeCounting a
  have hk : 0 < k := by
    by_contra h
    have hzero : primeCounting a = 0 := by omega
    have := primeCounting_eq_zero_iff.mp hzero
    omega
  let i := k - 1
  have hnext : i + 1 = k := by dsimp [i]; omega
  refine ⟨i, ?_, ?_⟩
  · have hi : i < count Nat.Prime (a + 1) := by
      change i < k
      dsimp [i]
      omega
    exact Nat.lt_succ_iff.mp ((lt_nth_iff_count_lt infinite_setOfPred_prime).mp hi)
  · rw [hnext]
    exact le_nth_count infinite_setOfPred_prime (a + 1)

/-- An open interval above 2 has no prime exactly when it fits inside
the closed span of two consecutive primes. -/
private theorem prime_free_interval_iff {a b : ℕ} (ha : 2 ≤ a) :
    (¬ ∃ q : ℕ, q.Prime ∧ a < q ∧ q < b) ↔
      ∃ i : ℕ, nth Nat.Prime i ≤ a ∧ b ≤ nth Nat.Prime (i + 1) := by
  constructor
  · intro hEmpty
    obtain ⟨i, hLeft, hRight⟩ := exists_prime_bracket ha
    refine ⟨i, hLeft, Nat.le_of_not_gt ?_⟩
    intro hInside
    exact hEmpty ⟨_, prime_nth_prime _, hRight, hInside⟩
  · rintro ⟨i, hLeft, hRight⟩ ⟨q, hPrime, hAbove, hBelow⟩
    obtain ⟨j, _, hj⟩ := exists_lt_card_nth_eq hPrime
    have hij : i < j := (nth_lt_nth infinite_setOfPred_prime).mp
      (hj.symm ▸ hLeft.trans_lt hAbove)
    have hji : j < i + 1 := (nth_lt_nth infinite_setOfPred_prime).mp
      (hj.symm ▸ hBelow.trans_le hRight)
    omega

/-- For the gap starting at `p`, the boundary two steps ahead in the
interleaved square and pronic sequence. -/
private def secondBoundary (p : ℕ) : ℕ :=
  let s := p.sqrt
  if p ≤ s * (s + 1) then (s + 1) ^ 2 else (s + 1) * (s + 2)

/-- A prime starting at or above 4 is at least `sqrt p + 2` below its
second boundary. Smaller gaps pass the boundary criterion automatically. -/
private theorem add_sqrt_le_secondBoundary {p : ℕ} (hp : p.Prime) (hp4 : 4 ≤ p) :
    p + (p.sqrt + 2) ≤ secondBoundary p := by
  let s := p.sqrt
  have hs : 2 ≤ s := Nat.le_sqrt.mpr hp4
  have hSquare : p < (s + 1) ^ 2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self s)
  change p + (s + 2) ≤
    (if p ≤ s * (s + 1) then (s + 1) ^ 2 else (s + 1) * (s + 2))
  split_ifs with hPhase
  · have hNotPrime : ¬ (s * (s + 1)).Prime := by
      rw [Nat.prime_mul_iff]
      omega
    have hStrict := hPhase.lt_of_ne fun eq => hNotPrime (eq ▸ hp)
    have hDiff : (s + 1) ^ 2 = s * (s + 1) + (s + 1) := by
      rw [pow_two, Nat.succ_mul]
    omega
  · have hDiff : (s + 1) * (s + 2) = (s + 1) ^ 2 + (s + 1) := by
      rw [pow_two, Nat.mul_succ]
    omega

/-- Long gaps starting at or below the pronic boundary within their square window. -/
def H1 : Prop := ∀ i : ℕ,
  let p := nth Nat.Prime i
  let q := nth Nat.Prime (i + 1)
  1476 ^ 2 ≤ p → p.sqrt + 2 ≤ q - p →
    p ≤ p.sqrt * (p.sqrt + 1) → q < (p.sqrt + 1) ^ 2

/-- Long gaps starting above the pronic boundary within their square window. -/
def H2 : Prop := ∀ i : ℕ,
  let p := nth Nat.Prime i
  let q := nth Nat.Prime (i + 1)
  1476 ^ 2 ≤ p → p.sqrt + 2 ≤ q - p →
    p.sqrt * (p.sqrt + 1) < p → q < (p.sqrt + 1) * (p.sqrt + 2)

theorem tail_of_gap_bounds (first : H1) (second : H2) {n : ℕ} (hn : 1476 < n) :
    (∃ p : ℕ, p.Prime ∧ n * (n - 1) < p ∧ p < n ^ 2) ∧
      (∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < n * (n + 1)) := by
  obtain ⟨r, hrPrime, hrLo, hrHi⟩ := (covered_451_1476 1476 (by decide) (by decide)).2
  obtain ⟨j, _, hj⟩ := exists_lt_card_nth_eq hrPrime
  have hLower : 1476 * (1476 + 1) ≤ n * (n - 1) := by
    rw [Nat.mul_comm n (n - 1)]
    exact Nat.mul_le_mul (by omega) hn
  have hOrdered : n * (n - 1) < n ^ 2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have gapBound (i : ℕ) {a : ℕ} (ha : r ≤ a) (hRight : a < nth Nat.Prime (i + 1)) :
      nth Nat.Prime (i + 1) < secondBoundary (nth Nat.Prime i) := by
    let p := nth Nat.Prime i
    let q := nth Nat.Prime (i + 1)
    have hIndex : j < i + 1 := (nth_lt_nth infinite_setOfPred_prime).mp
      (hj.symm ▸ ha.trans_lt hRight)
    have hStart : 1476 ^ 2 ≤ p := by
      have hrp : r ≤ p := hj ▸ nth_monotone infinite_setOfPred_prime (by omega : j ≤ i)
      exact hrLo.le.trans hrp
    by_cases hLong : p.sqrt + 2 ≤ q - p
    · have firstBound := first i hStart hLong
      have secondBound := second i hStart hLong
      change q < (if p ≤ p.sqrt * (p.sqrt + 1)
        then (p.sqrt + 1) ^ 2 else (p.sqrt + 1) * (p.sqrt + 2))
      split_ifs with hPhase
      · exact firstBound hPhase
      · exact secondBound (Nat.lt_of_not_ge hPhase)
    · have hSafe := add_sqrt_le_secondBoundary (prime_nth_prime i) (by omega : 4 ≤ p)
      change q < secondBoundary p
      change p + (p.sqrt + 2) ≤ secondBoundary p at hSafe
      omega
  have hCoarse (p : ℕ) : secondBoundary p ≤ (p.sqrt + 1) * (p.sqrt + 2) := by
    unfold secondBoundary
    dsimp only
    split
    · rw [pow_two]
      exact Nat.mul_le_mul_left _ (by omega)
    · exact le_rfl
  have hrLeft : r ≤ n * (n - 1) := hrHi.le.trans hLower
  constructor
  · by_contra hEmpty
    obtain ⟨i, hLeft, hRight⟩ := (prime_free_interval_iff (by omega :
      2 ≤ n * (n - 1))).mp hEmpty
    let p := nth Nat.Prime i
    let s := p.sqrt
    have hGap := gapBound i hrLeft (hOrdered.trans_le hRight)
    have hs : s < n := Nat.sqrt_lt'.mpr (hLeft.trans_lt hOrdered)
    have hBound : secondBoundary p ≤ n ^ 2 := by
      by_cases hIndex : s + 1 = n
      · have hPhase : p ≤ s * (s + 1) := by
          simpa only [← hIndex, Nat.add_sub_cancel, Nat.mul_comm (s + 1) s] using hLeft
        change (if p ≤ s * (s + 1) then (s + 1) ^ 2 else (s + 1) * (s + 2)) ≤ n ^ 2
        rw [if_pos hPhase, hIndex]
      · have hProduct : (s + 1) * (s + 2) ≤ n * n :=
          Nat.mul_le_mul (by omega) (by omega)
        exact (hCoarse p).trans (by simpa only [pow_two] using hProduct)
    exact (not_lt_of_ge (hBound.trans hRight)) hGap
  · by_contra hEmpty
    obtain ⟨i, hLeft, hRight⟩ := (prime_free_interval_iff (by omega :
      2 ≤ n ^ 2)).mp hEmpty
    let p := nth Nat.Prime i
    have hSquarePronic : n ^ 2 < n * (n + 1) := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have hGap := gapBound i (hrLeft.trans hOrdered.le) (hSquarePronic.trans_le hRight)
    have hSquareNotPrime : ¬ (n ^ 2).Prime := by
      rw [pow_two, Nat.prime_mul_iff]
      omega
    have hpStrict : p < n ^ 2 := hLeft.lt_of_ne fun eq =>
      hSquareNotPrime (eq ▸ prime_nth_prime i)
    have hs : p.sqrt < n := Nat.sqrt_lt'.mpr hpStrict
    have hBound : secondBoundary p ≤ n * (n + 1) :=
      (hCoarse p).trans (Nat.mul_le_mul (by omega) (by omega))
    exact (not_lt_of_ge (hBound.trans hRight)) hGap

theorem main : H1 → H2 → OMA.R_oeis_a008621_R1_H2_R1.H2 := by
  intro first second n hn _hPositive
  by_cases hLarge : 1476 < n
  · exact tail_of_gap_bounds first second hLarge
  · exact covered_451_1476 n (by omega) (by omega)

section WeightedInterval

open Finset ArithmeticFunction

/-- The mixed difference of the discrete primitive is the sum of overlapping windows. -/
theorem weighted_mixed_difference_eq (w : ℕ → ℝ) (a h k : ℕ) :
    let primitive := fun x : ℕ => ∑ j ∈ range x, ∑ p ∈ Iic j, w p
    primitive (a + h + k) - primitive (a + k) - (primitive (a + h) - primitive a) =
      ∑ j ∈ range h, ∑ p ∈ Ioc (a + j) (a + j + k), w p := by
  dsimp only
  rw [show a + h + k = a + k + h by omega]
  rw [Finset.sum_range_add _ (a + k) h, Finset.sum_range_add _ a h]
  simp only [add_sub_cancel_left, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [show a + k + j = a + j + k by omega]
  have hsub : Iic (a + j) ⊆ Iic (a + j + k) :=
    Finset.Iic_subset_Iic.mpr (Nat.le_add_right _ _)
  rw [← Finset.sum_sdiff_eq_sub hsub]
  have hInterval : Iic (a + j + k) \ Iic (a + j) = Ioc (a + j) (a + j + k) := by
    ext p
    simp only [Finset.mem_sdiff, Finset.mem_Iic, Finset.mem_Ioc, not_le]
    exact and_comm
  rw [hInterval]

/-- The weighted prime-power contribution must exceed the contribution of
proper prime powers exactly when the open interval contains a prime. -/
theorem prime_in_half_iff_weighted_vonMangoldt {a n : ℕ} (hn : 2 ≤ n) :
    let h := n / 2
    let k := n - h
    (∃ p : ℕ, p.Prime ∧ a < p ∧ p < a + n) ↔
      (∑ j ∈ range h, ∑ p ∈ (Ioc (a + j) (a + j + k)).filter (fun p => ¬ p.Prime),
        vonMangoldt p) <
      ∑ j ∈ range h, ∑ p ∈ Ioc (a + j) (a + j + k), vonMangoldt p := by
  let h := n / 2
  let k := n - h
  change _ ↔ (∑ j ∈ range h, ∑ p ∈ (Ioc (a + j) (a + j + k)).filter
    (fun p => ¬ p.Prime), vonMangoldt p) <
      ∑ j ∈ range h, ∑ p ∈ Ioc (a + j) (a + j + k), vonMangoldt p
  let w := fun p : ℕ => if p.Prime then Real.log (p : ℝ) else 0
  have hDecompose (p : ℕ) :
      vonMangoldt p = w p + (if ¬ p.Prime then vonMangoldt p else 0) := by
    by_cases hp : p.Prime
    · simp [w, hp, vonMangoldt_apply_prime hp]
    · simp [w, hp]
  have hTotal :
      (∑ j ∈ range h, ∑ p ∈ Ioc (a + j) (a + j + k), vonMangoldt p) =
        (∑ j ∈ range h, ∑ p ∈ Ioc (a + j) (a + j + k), w p) +
        ∑ j ∈ range h, ∑ p ∈ (Ioc (a + j) (a + j + k)).filter
          (fun p => ¬ p.Prime), vonMangoldt p := by
    simp_rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    exact Finset.sum_congr rfl (fun p _ => hDecompose p)
  rw [hTotal, lt_add_iff_pos_left]
  have hWidths : 0 < h ∧ 0 < k ∧ h + k = n := by dsimp [h, k]; omega
  have hNonneg (p : ℕ) : 0 ≤ w p := by
    by_cases hp : p.Prime
    · simpa [w, hp] using (Real.log_pos (by exact_mod_cast hp.one_lt : (1 : ℝ) < p)).le
    · simp [w, hp]
  constructor
  · rintro ⟨p, hp, hpa, hpb⟩
    let j := p - (a + k)
    have hj : j ∈ range h := Finset.mem_range.mpr (by dsimp [j]; omega)
    have hpMem : p ∈ Ioc (a + j) (a + j + k) := Finset.mem_Ioc.mpr
      ⟨by dsimp [j]; omega, by dsimp [j]; omega⟩
    have hpWeight : 0 < w p := by
      simp only [w, if_pos hp]
      exact Real.log_pos (by exact_mod_cast hp.one_lt)
    have hpLe : w p ≤ ∑ q ∈ Ioc (a + j) (a + j + k), w q :=
      Finset.single_le_sum (fun q _ => hNonneg q) hpMem
    have hjLe : (∑ q ∈ Ioc (a + j) (a + j + k), w q) ≤
        ∑ i ∈ range h, ∑ q ∈ Ioc (a + i) (a + i + k), w q :=
      Finset.single_le_sum (f := fun i => ∑ q ∈ Ioc (a + i) (a + i + k), w q)
        (fun _ _ => Finset.sum_nonneg (fun q _ => hNonneg q)) hj
    exact hpWeight.trans_le (hpLe.trans hjLe)
  · intro hPos
    by_contra hEmpty
    have hZero : ∑ j ∈ range h, ∑ p ∈ Ioc (a + j) (a + j + k), w p = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hjlt := Finset.mem_range.mp hj
      apply Finset.sum_eq_zero
      intro p hp
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hp
      have hpNotPrime : ¬ p.Prime := fun hpPrime =>
        hEmpty ⟨p, hpPrime, by omega, by omega⟩
      simp [w, hpNotPrime]
    rw [hZero] at hPos
    exact lt_irrefl 0 hPos

end WeightedInterval

end OMA.R_oeis_a008621_R1_H2_R1_H2_R1
