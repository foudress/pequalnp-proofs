import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143747_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 8]⟩,
    ⟨.and, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143747_aux

theorem PEqualNP.Outside.L_meta_143747 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3602934677477785600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143747_aux.witness, PEqualNP.Outside.L_meta_143747_aux.basis, by decide, ?_⟩
  decide +kernel
