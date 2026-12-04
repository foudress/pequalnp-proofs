import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16354_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.not, [10]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [1, 12]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.or, [11, 5]⟩,
    ⟨.and, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16354_aux

theorem PEqualNP.Outside.L_lib_16354 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757311504949641248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16354_aux.witness, PEqualNP.Outside.L_lib_16354_aux.basis, by decide, ?_⟩
  decide +kernel
