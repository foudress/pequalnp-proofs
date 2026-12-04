import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146599_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146599_aux

theorem PEqualNP.Outside.L_meta_146599 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72340172838080785 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146599_aux.witness, PEqualNP.Outside.L_meta_146599_aux.basis, by decide, ?_⟩
  decide +kernel
