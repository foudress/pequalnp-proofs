import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160441_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.or, [2, 4]⟩,
    ⟨.or, [2, 1]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.and, [9, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160441_aux

theorem PEqualNP.Outside.L_meta_160441 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863640149782776 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160441_aux.witness, PEqualNP.Outside.L_meta_160441_aux.basis, by decide, ?_⟩
  decide +kernel
