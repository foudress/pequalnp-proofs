import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16599_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.not, [7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.or, [6, 13]⟩,
    ⟨.and, [11, 14]⟩,
    ⟨.and, [5, 12]⟩,
    ⟨.or, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16599_aux

theorem PEqualNP.Outside.L_lib_16599 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746990491636394688 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16599_aux.witness, PEqualNP.Outside.L_lib_16599_aux.basis, by decide, ?_⟩
  decide +kernel
