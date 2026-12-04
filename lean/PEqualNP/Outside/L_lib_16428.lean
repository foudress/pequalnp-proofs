import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16428_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.and, [6, 9]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [12, 1]⟩,
    ⟨.or, [11, 13]⟩,
    ⟨.not, [10]⟩,
    ⟨.and, [14, 8]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16428_aux

theorem PEqualNP.Outside.L_lib_16428 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225127232861309183 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16428_aux.witness, PEqualNP.Outside.L_lib_16428_aux.basis, by decide, ?_⟩
  decide +kernel
