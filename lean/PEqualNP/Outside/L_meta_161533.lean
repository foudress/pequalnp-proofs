import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_161533_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_161533_aux

theorem PEqualNP.Outside.L_meta_161533 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197820543261247488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_161533_aux.witness, PEqualNP.Outside.L_meta_161533_aux.basis, by decide, ?_⟩
  decide +kernel
