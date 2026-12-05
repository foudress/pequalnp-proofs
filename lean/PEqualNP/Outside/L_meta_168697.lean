import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168697_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 0]⟩,
    ⟨.and, [5, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.or, [6, 9]⟩,
    ⟨.and, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_168697_aux

theorem PEqualNP.Outside.L_meta_168697 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777136968461548 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_168697_aux.witness, PEqualNP.Outside.L_meta_168697_aux.basis, by decide, ?_⟩
  decide +kernel
