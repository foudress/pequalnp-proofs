import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16602_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 4]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [5, 11]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.or, [15, 14]⟩,
    ⟨.and, [13, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16602_aux

theorem PEqualNP.Outside.L_lib_16602 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6150866286293313124 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16602_aux.witness, PEqualNP.Outside.L_lib_16602_aux.basis, by decide, ?_⟩
  decide +kernel
