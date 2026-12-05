import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150318_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 2]⟩,
    ⟨.or, [4, 2]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 6]⟩,
    ⟨.and, [9, 7]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150318_aux

theorem PEqualNP.Outside.L_meta_150318 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678300142816850000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_150318_aux.witness, PEqualNP.Outside.L_meta_150318_aux.basis, by decide, ?_⟩
  decide +kernel
