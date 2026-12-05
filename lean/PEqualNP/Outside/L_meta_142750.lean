import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142750_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 0]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [8, 7]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142750_aux

theorem PEqualNP.Outside.L_meta_142750 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395257813403648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_142750_aux.witness, PEqualNP.Outside.L_meta_142750_aux.basis, by decide, ?_⟩
  decide +kernel
