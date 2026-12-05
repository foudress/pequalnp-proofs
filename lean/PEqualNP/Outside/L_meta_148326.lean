import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148326_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.or, [6, 8]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148326_aux

theorem PEqualNP.Outside.L_meta_148326 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297266432519482026 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148326_aux.witness, PEqualNP.Outside.L_meta_148326_aux.basis, by decide, ?_⟩
  decide +kernel
