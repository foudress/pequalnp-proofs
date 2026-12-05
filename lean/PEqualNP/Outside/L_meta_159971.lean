import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159971_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.and, [2, 1]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159971_aux

theorem PEqualNP.Outside.L_meta_159971 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4551519823032483840 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_159971_aux.witness, PEqualNP.Outside.L_meta_159971_aux.basis, by decide, ?_⟩
  decide +kernel
