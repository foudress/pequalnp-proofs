import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_17159_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 2]⟩,
    ⟨.not, [3]⟩,
    ⟨.or, [4, 7]⟩,
    ⟨.and, [5, 0]⟩,
    ⟨.and, [4, 9]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [11, 6]⟩,
    ⟨.or, [2, 9]⟩,
    ⟨.and, [8, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 10]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_17159_aux

theorem PEqualNP.Outside.L_lib_17159 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659332696947620876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_17159_aux.witness, PEqualNP.Outside.L_lib_17159_aux.basis, by decide, ?_⟩
  decide +kernel
