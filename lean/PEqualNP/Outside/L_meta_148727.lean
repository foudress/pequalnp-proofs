import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148727_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148727_aux

theorem PEqualNP.Outside.L_meta_148727 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72057593178934476 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148727_aux.witness, PEqualNP.Outside.L_meta_148727_aux.basis, by decide, ?_⟩
  decide +kernel
