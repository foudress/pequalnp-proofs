import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16629_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 5]⟩,
    ⟨.and, [2, 0]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 10]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 13]⟩,
    ⟨.or, [14, 1]⟩,
    ⟨.and, [12, 15]⟩,
    ⟨.or, [16, 11]⟩], 17⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16629_aux

theorem PEqualNP.Outside.L_lib_16629 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085279188757228748 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16629_aux.witness, PEqualNP.Outside.L_lib_16629_aux.basis, by decide, ?_⟩
  decide +kernel
