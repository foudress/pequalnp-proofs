import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149916_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_149916_aux

theorem PEqualNP.Outside.L_meta_149916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086174628543201280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_149916_aux.witness, PEqualNP.Outside.L_meta_149916_aux.basis, by decide, ?_⟩
  decide +kernel
