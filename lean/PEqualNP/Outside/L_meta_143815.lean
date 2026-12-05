import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143815_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 3]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143815_aux

theorem PEqualNP.Outside.L_meta_143815 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71833293665861631 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143815_aux.witness, PEqualNP.Outside.L_meta_143815_aux.basis, by decide, ?_⟩
  decide +kernel
