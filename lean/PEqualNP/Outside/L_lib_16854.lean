import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_16854_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [9, 6]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [12, 4]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.not, [11]⟩,
    ⟨.or, [14, 15]⟩], 16⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_lib_16854_aux

theorem PEqualNP.Outside.L_lib_16854 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16703646302324327695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 := by
  refine ⟨PEqualNP.Outside.L_lib_16854_aux.witness, PEqualNP.Outside.L_lib_16854_aux.basis, by decide, ?_⟩
  decide +kernel
