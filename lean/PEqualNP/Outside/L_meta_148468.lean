import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148468_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [5, 3]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148468_aux

theorem PEqualNP.Outside.L_meta_148468 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578661996415431424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148468_aux.witness, PEqualNP.Outside.L_meta_148468_aux.basis, by decide, ?_⟩
  decide +kernel
