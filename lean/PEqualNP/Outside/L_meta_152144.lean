import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152144_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 4]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.and, [8, 9]⟩,
    ⟨.and, [10, 5]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_152144_aux

theorem PEqualNP.Outside.L_meta_152144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8246918781251616768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_152144_aux.witness, PEqualNP.Outside.L_meta_152144_aux.basis, by decide, ?_⟩
  decide +kernel
