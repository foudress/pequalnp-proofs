import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16813_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [12, 11]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.not, [13]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16813_aux

theorem PEqualNP.Outside.L_lib_16813 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6230445296644169968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16813_aux.witness, PEqualNP.Outside.L_lib_16813_aux.basis, by decide, ?_⟩
  decide +kernel
