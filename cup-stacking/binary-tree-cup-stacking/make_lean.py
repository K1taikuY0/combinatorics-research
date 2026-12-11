"""Write the Lean declarations from the standalone JSON witnesses."""

import json
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def render(data):
    source = ['import CupReplay', '', 'namespace BinaryCertificates', '', 'open CupReplay', '',
              'set_option maxRecDepth 4096', '', 'def witness : Nat → Nat → Option (List Step)']
    for h, rows in enumerate(data):
        for d, moves in enumerate(rows):
            if moves is None:
                continue
            pairs = [f'({x}, {y})' for x, y in moves]
            source.append(f'  | {h}, {d} => some [')
            source.extend('      ' + ', '.join(pairs[i:i + 10]) + (',' if i + 10 < len(pairs) else '')
                          for i in range(0, len(pairs), 10))
            source.append('    ]')
    source.extend(['  | _, _ => none', '',
                   'def run (h t : Nat) : Bool :=',
                   '  match witness h (depth t) with',
                   '  | none => false',
                   '  | some moves => checks treeDistance (order h) t (orientSteps t moves)', '',
                   'theorem run_sound {h t : Nat} (checked : run h t = true) :',
                   '    Stackable treeDistance (order h) t := by',
                   '  unfold run at checked',
                   '  split at checked',
                   '  · contradiction',
                   '  · exact checks_sound checked', ''])
    source.extend(['def covered (h d : Nat) : Bool :=',
                   '  (witness h d).isSome', '',
                   'theorem all_recorded_targets :',
                   f'    ∀ h : Fin {len(data)}, ∀ t : Fin (order h.val),',
                   '      covered h.val (depth (t.val + 1)) = true → run h.val (t.val + 1) = true := by',
                   '  native_decide', ''])
    for h in range(4, 8):
        source.extend([f'theorem all_targets_height_{h} (t : Fin (order {h})) :',
                        f'    Stackable treeDistance (order {h}) (t.val + 1) := by',
                        '  apply run_sound', f'  apply all_recorded_targets ⟨{h}, by decide⟩ t',
                        f'  exact (show ∀ v : Fin (order {h}), covered {h} (depth (v.val + 1)) = true by native_decide) t', ''])
    source.extend(['end BinaryCertificates', '', '#print axioms BinaryCertificates.all_targets_height_7', ''])
    return '\n'.join(source)


if __name__ == '__main__':
    data = json.loads((ROOT / 'certificates.json').read_text(encoding='utf-8'))
    (ROOT / 'BinaryCertificates.lean').write_text(render(data), encoding='utf-8', newline='\n')
