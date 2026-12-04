import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16449_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [7, 9]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [13, 3]⟩,
    ⟨.and, [14, 12]⟩,
    ⟨.or, [16, 15]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16449_aux

theorem PEqualNP.Outside.L_lib_16449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889100973786633493 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16449_aux.witness, PEqualNP.Outside.L_lib_16449_aux.basis, by decide, ?_⟩
  decide +kernel
