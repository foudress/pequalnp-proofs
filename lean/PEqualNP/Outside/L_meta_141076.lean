import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141076_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [1, 0]⟩,
    ⟨.or, [7, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141076_aux

theorem PEqualNP.Outside.L_meta_141076 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17718557197709145572 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_141076_aux.witness, PEqualNP.Outside.L_meta_141076_aux.basis, by decide, ?_⟩
  decide +kernel
