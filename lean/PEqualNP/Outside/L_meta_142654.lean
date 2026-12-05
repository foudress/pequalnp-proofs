import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142654_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 3]⟩,
    ⟨.or, [4, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142654_aux

theorem PEqualNP.Outside.L_meta_142654 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967074180051763 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142654_aux.witness, PEqualNP.Outside.L_meta_142654_aux.basis, by decide, ?_⟩
  decide +kernel
