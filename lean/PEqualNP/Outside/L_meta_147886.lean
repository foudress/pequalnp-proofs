import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147886_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147886_aux

theorem PEqualNP.Outside.L_meta_147886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259400836029644928 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147886_aux.witness, PEqualNP.Outside.L_meta_147886_aux.basis, by decide, ?_⟩
  decide +kernel
