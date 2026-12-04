import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16778_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [3, 1]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.and, [8, 4]⟩,
    ⟨.or, [4, 5]⟩,
    ⟨.or, [11, 10]⟩,
    ⟨.and, [6, 13]⟩,
    ⟨.not, [14]⟩,
    ⟨.or, [12, 6]⟩,
    ⟨.and, [15, 16]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16778_aux

theorem PEqualNP.Outside.L_lib_16778 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (375774831968647930 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16778_aux.witness, PEqualNP.Outside.L_lib_16778_aux.basis, by decide, ?_⟩
  decide +kernel
