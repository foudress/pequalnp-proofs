import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148697_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 0]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148697_aux

theorem PEqualNP.Outside.L_meta_148697 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835058054208421887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_148697_aux.witness, PEqualNP.Outside.L_meta_148697_aux.basis, by decide, ?_⟩
  decide +kernel
