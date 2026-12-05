import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148284_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 7]⟩], 8⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148284_aux

theorem PEqualNP.Outside.L_meta_148284 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229670572276580352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148284_aux.witness, PEqualNP.Outside.L_meta_148284_aux.basis, by decide, ?_⟩
  decide +kernel
