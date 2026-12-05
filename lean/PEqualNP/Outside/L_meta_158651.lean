import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158651_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.or, [9, 10]⟩,
    ⟨.or, [6, 11]⟩,
    ⟨.and, [12, 1]⟩], 13⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158651_aux

theorem PEqualNP.Outside.L_meta_158651 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395257822334088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_158651_aux.witness, PEqualNP.Outside.L_meta_158651_aux.basis, by decide, ?_⟩
  decide +kernel
