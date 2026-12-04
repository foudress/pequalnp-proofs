import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16721_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [2, 11]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.and, [14, 10]⟩,
    ⟨.or, [15, 13]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16721_aux

theorem PEqualNP.Outside.L_lib_16721 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9155657844443294208 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 := by
  refine ⟨PEqualNP.Outside.L_lib_16721_aux.witness, PEqualNP.Outside.L_lib_16721_aux.basis, by decide, ?_⟩
  decide +kernel
