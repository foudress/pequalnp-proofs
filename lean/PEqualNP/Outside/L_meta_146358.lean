import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146358_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [10, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146358_aux

theorem PEqualNP.Outside.L_meta_146358 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395257826511048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146358_aux.witness, PEqualNP.Outside.L_meta_146358_aux.basis, by decide, ?_⟩
  decide +kernel
