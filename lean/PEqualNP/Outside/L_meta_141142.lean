import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141142_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 2]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141142_aux

theorem PEqualNP.Outside.L_meta_141142 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961125726988960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141142_aux.witness, PEqualNP.Outside.L_meta_141142_aux.basis, by decide, ?_⟩
  decide +kernel
