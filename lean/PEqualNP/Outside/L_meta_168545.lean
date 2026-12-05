import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168545_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 1]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [2, 5]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168545_aux

theorem PEqualNP.Outside.L_meta_168545 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361553035129520128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168545_aux.witness, PEqualNP.Outside.L_meta_168545_aux.basis, by decide, ?_⟩
  decide +kernel
