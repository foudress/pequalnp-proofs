import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145567_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [4, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145567_aux

theorem PEqualNP.Outside.L_meta_145567 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443647848965734400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145567_aux.witness, PEqualNP.Outside.L_meta_145567_aux.basis, by decide, ?_⟩
  decide +kernel
