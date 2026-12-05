import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156607_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 2]⟩,
    ⟨.and, [9, 6]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_156607_aux

theorem PEqualNP.Outside.L_meta_156607 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070958216455975104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_156607_aux.witness, PEqualNP.Outside.L_meta_156607_aux.basis, by decide, ?_⟩
  decide +kernel
